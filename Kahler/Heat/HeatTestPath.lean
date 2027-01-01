module

public import Kahler.Heat.HeatPath
public import Kahler.ShiftedL2
import Kahler.Energy.CoverAubinFirstVariation

/-! # Classical heat evolution as a path of L² tests

In complex time s the real heat solution must be evaluated at s/2.
Positive times give twice differentiable spatial tests and an L² time
derivative. The continuity at zero only uses the continuous initial trace.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [CompactSpace X] {a : ComplexCover ι κ X} {k : a.Potential} {u : ℝ → C(X, ℝ)}

/-- Working first in the uniform norm keeps differentiation independent
of the choice of volume. -/
theorem HeatEvolution.half_deriv (h : k.HeatEvolution u) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => u (r/2))
      (k.lcmaTest k ⟨u (s/2),h.space _ (half_pos hs)⟩) s := by
  let g (r : ℝ) (x : X) := 2 * k.laplacian (u r) x
  have cg : ContinuousOn (Function.uncurry g) (Ioi 0 ×ˢ univ) :=
    continuousOn_const.mul h.laplace
  have d := TimeIntegral.deriv_continuousMap (p := u) isOpen_Ioi (half_pos hs) cg h.time
  apply (d.scomp s ((hasDerivAt_id' s).div_const 2)).congr_deriv
  ext x
  simp [lcmaTest_apply,ratio,g]

variable [MeasurableSpace X] [BorelSpace X]

theorem HeatPath.toLp_half_cont (h : k.HeatPath u) (μ : Measure X) [IsFiniteMeasure μ] :
    ContinuousOn (fun s : ℝ => ContinuousMap.toLp 2 μ ℝ (u (s/2))) (Ici 0) := by
  have cu : ContinuousOn u (Ici 0) := ContinuousMap.continuousOn_of_continuousOn_uncurry u h.cont
  exact (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp_continuousOn
    (cu.comp (continuous_id.div_const 2).continuousOn (fun _ hs => div_nonneg hs zero_le_two))

variable [Fintype κ] [Nonempty X]

/-- On the background the linearized operator equals the complex Laplacian. -/
theorem HeatPath.toLp_half_deriv (h : k.HeatPath u)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (s : ℝ) (hs : 0 < s) :
    ∃ ξ : a.Test, ξ.val = ⇑(u (s/2)) ∧
      HasDerivAt (fun r : ℝ => ContinuousMap.toLp 2 (k.probability ν) ℝ (u (r/2)))
        (k.lcmaL2 k ν ξ) s :=
  ⟨⟨u (s/2),h.space _ (half_pos hs)⟩,rfl,
    (ContinuousMap.toLp (E := ℝ) 2 (k.probability ν) ℝ).hasFDerivAt.comp_hasDerivAt s
      (h.toHeatEvolution.half_deriv s hs)⟩

end Kahler.ComplexCover.Potential
