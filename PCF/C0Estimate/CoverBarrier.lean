module

public import Kahler.Parabolic.ParabolicExtrema
public import PCF.C0Estimate.CoverMomentEvolution
public import PCF.C0Estimate.WaitingTime
import Mathlib.Tactic.Ring

/-! # Two parabolic barriers on a closed time cylinder

The elapsed time starts at zero, so no pointwise estimate of F is
used at the left endpoint. Differentiate only at interior times of
the original solution, including the top of any shorter cylinder.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory Set

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  {φ : ℝ → H} {I : Set ℝ} {s T : ℝ}

def barrier (φ : ℝ → H) (s c t : ℝ) (x : M) :=
  (t - s) * m.F (φ t) x + c * m.potential (φ t) x

def rate (φ : ℝ → H) (s c t : ℝ) (x : M) :=
  m.F (φ t) x + (t - s) * m.lapV d.lapF (φ t) x +
    c * PCF.velocity (m.F (φ t) x) (m.P (φ t) x) (m.entropy (φ t))

theorem barrier_continuous (ends : d.ThroughBoundary) (sol : m.Solution φ I)
    (sub : Icc s T ⊆ I) (c : ℝ) :
    ContinuousOn (Function.uncurry (barrier (m := m) φ s c)) (Icc s T ×ˢ univ) :=
  (((continuousOn_fst.sub continuousOn_const).mul (ends.density φ I sol.1)).add
    (continuousOn_const.mul (ends.potential φ I sol.1))).mono (prod_mono sub (Subset.refl _))

include d in
theorem barrier_twice (φ : ℝ → H) (s c t : ℝ) : a.Twice (barrier (m := m) φ s c t) :=
  fun i => (contDiffOn_const.mul (d.smoothF _ i)).add
    (contDiffOn_const.mul (d.smoothPotential _ i))

theorem barrier_deriv (sol : m.Solution φ I) (inside : Ioc s T ⊆ interior I)
    (c : ℝ) (t : ℝ) (ht : t ∈ Ioc s T) (x : M) :
    HasDerivWithinAt (fun r => barrier (m := m) φ s c r x) (d.rate φ s c t x) (Icc s T) t := by
  have v := (sol.2 t (interior_subset (inside ht)) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp (inside ht))
  have z := (((hasDerivAt_id' t).sub_const s).mul
    (d.density_deriv sol (inside ht) x)).add (v.const_mul c)
  simpa only [one_mul] using! z.hasDerivWithinAt (s := Icc s T)

/-- Both signs of (3.42)–(3.43) before estimation. -/
theorem barrier_residual (tr : d.Trace) (φ : ℝ → H) (s c t : ℝ) (x : M) :
    d.rate φ s c t x - (d.u (φ t)).laplacian (barrier (m := m) φ s c t) x =
    PCF.Estimates.Waiting.residual (t-s) c (m.F (φ t) x) (m.P (φ t) x) (m.entropy (φ t))
      m.n m.Rbar (m.trace (φ t) x) (m.ric (φ t) x) := by
  unfold barrier
  rw [(d.u _).laplacian_linear (d.smoothF _) (d.smoothPotential _), d.lapPotential tr]
  unfold rate lapV lapF PCF.velocity PCF.Estimates.Waiting.residual
  ring

end PCF.Flow.Model.InCharts
