module

public import Kahler.NormalCover
public import Kahler.CoverParameter
public import Kahler.TimeDerivative
public import Kahler.TimeIntegral

/-! # Joint regularity in fixed coordinates

Freeze the normal coordinates at the reference time. No derivative of
the choice of frame occurs. In fixed charts the time derivative is the
Fréchet derivative in direction (1,0). Chartwise continuity of values
also suffices at endpoints where there need not be any derivative.
-/
@[expose] public section
namespace Kahler
open Filter Set MeasureTheory TimeIntegral
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {I : Set ℝ} {t : ℝ} {k : WithTop ℕ∞}
  {φ : ℝ → M → ℝ}

namespace ComplexCover

/-- Evaluate the jointly regular function at one fixed spatial point. -/
theorem time_at (a : ComplexCover ι κ M)
    (h : ∀ i y, y ∈ (a.e i).source →
      ContDiffAt ℝ k (Function.uncurry fun r z => φ r (a.e i z)) (t,y))
    (x : M) : ContDiffAt ℝ k (fun r => φ r x) t := by
  have hc : ContDiffAt ℝ k (fun r : ℝ => (r,a.point x)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  simpa only [Function.comp_def, Function.uncurry_apply_pair, point_eq] using
    (h (a.index x) _ (a.point_mem x)).comp t hc

/-- The point chart is kept fixed as r varies. -/
theorem Potential.param_joint [DecidableEq ι] (b u : a.Potential) (hk : k ≤ 4)
    (h : ∀ i y, y ∈ (a.e i).source →
      ContDiffAt ℝ k (Function.uncurry fun r z => φ r (a.e i z)) (t,y)) (x : M) :
    ContDiffAt ℝ k (Function.uncurry fun r z => φ r (b.param u x z)) (t,0) := by
  have hc : ContDiffAt ℝ k (fun p : ℝ × (ι → ℂ) => (p.1,(b.coordinates u x).map p.2)) (t,0) :=
    contDiffAt_fst.prodMk ((((b.coordinates u x).coord.smooth_at.restrict_scalars ℝ).of_le
      hk).comp (t,0) contDiffAt_snd)
  exact (h (a.index x) _ (b.param_mem u x).self_of_nhds).comp (t,0) hc

theorem Potential.param_joint_centered [DecidableEq ι] (b u : a.Potential) (hk : k ≤ 4)
    (h : ∀ i y, y ∈ (a.e i).source →
      ContDiffAt ℝ k (Function.uncurry fun r z => φ r (a.e i z)) (t,y)) (o x : M) :
    ContDiffAt ℝ k (Function.uncurry fun r z => φ r (b.param u x z) - φ r o) (t,0) :=
  (b.param_joint u hk h x).sub ((a.time_at h o).comp (t,0) contDiffAt_fst)

end ComplexCover

/-- The same chartwise C¹ condition applies separately to the test
function and to the log volume. -/
theorem TimeIntegral.Moving.of_cover [MeasurableSpace M] {ν : Measure M} {μ : ℝ → Measure M}
    {F : ℝ → M → ℝ} (a : ComplexCover ι κ M) (f : Family ν μ φ F I)
    (hφ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry fun r y => φ r (a.e i y))
      (interior I ×ˢ (a.e i).source))
    (hF : ∀ i, ContDiffOn ℝ 1 (Function.uncurry fun r y => F r (a.e i y))
      (interior I ×ˢ (a.e i).source)) :
    Moving ν μ φ F I := by
  obtain ⟨_, v, d⟩ := a.time_regular hφ
  obtain ⟨_, w, e⟩ := a.time_regular hF
  exact ⟨f,v,w,d,e⟩

end Kahler
