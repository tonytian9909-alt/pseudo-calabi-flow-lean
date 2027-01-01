module

public import Kahler.ComplexCoordinates
import Kahler.ScalarHessian
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Localizing a smooth datum without changing transverse equations

The initial extension agrees with the datum on a neighborhood. On
this neighborhood the additional cutoff depends on just one complex
coordinate, leaving all other antiholomorphic equations unchanged.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Metric Set ComplexHessian
open scoped ContDiff Topology

theorem extend_smooth_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {U : Set E} {a : E} {g : E → F}
    (op : IsOpen U) (ha : a ∈ U) (s : ContDiffOn ℝ n g U) :
    ∃ G : E → F, ContDiff ℝ n G ∧ G =ᶠ[𝓝 a] g := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds ha)
  let b : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => b y • g y,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases h : x ∈ U
    · exact b.contDiff.contDiffAt.smul (s.contDiffAt (op.mem_nhds h))
    have ht : x ∉ tsupport b := by rw [b.tsupport_eq]; exact mt (@sub x) h
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
    exact (congrArg (· • g y) hy).trans (zero_smul ℝ _)
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy,Pi.one_apply,one_smul]

namespace ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

theorem dbar_coordinate_mul {j i : ι} (ne : j ≠ i) {b : ℂ → ℂ} {g : W → ℂ} {z : W}
    (db : DifferentiableAt ℝ b (z i)) (dg : DifferentiableAt ℝ g z) :
    dbar (X j) (Y j) (fun y => b (y i) * g y) z = b (z i) * dbar (X j) (Y j) g z := by
  let p : W →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have d := db.hasFDerivAt.comp z p.hasFDerivAt
  have zero : dbar (X j) (Y j) (b ∘ p) z = 0 := by
    rw [dbar,d.fderiv]
    simp [p,X,Y,ne.symm]
  change dbar _ _ (fun y => (b ∘ p) y * g y) z = _
  rw [dbar_eq,ScalarHessian.dir_mul _ _ _ d.differentiableAt dg,← dbar_eq,zero,mul_zero,add_zero]
  rfl

end ComplexCoordinates
end Kahler
