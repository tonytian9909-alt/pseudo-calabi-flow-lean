module

public import Kahler.JointCover
public import Kahler.CoverParameter
public import Kahler.CoverProbability
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! # Joint continuity up to time endpoints

Take the time derivative within the parameter domain, while computing
spatial derivatives on open charts. The latter need no regularity of
the parameter set itself.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory

theorem ComplexHessian.joint_dbar_on {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {D : Set T}
    {f : T → E → ℂ} {m : WithTop ℕ∞} (X Y : E) (ho : IsOpen U)
    (h : ContDiffOn ℝ (m+1) (Function.uncurry f) (D ×ˢ U)) :
    ContDiffOn ℝ m (Function.uncurry fun r => dbar X Y (f r)) (D ×ˢ U) := by
  have d := h.fderiv_right ho
  exact ((d.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (d.clm_apply contDiffOn_const))).div_const _

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  (a : ComplexCover ι κ M) {D : Set ℝ} {φ : ℝ → M → ℝ}

/-- One-sided speeds in a chart agree with the time component of the
joint derivative. In particular the endpoint values vary continuously. -/
theorem time_regular_within (hd : UniqueDiffOn ℝ D)
    (reg : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) :
    ContinuousOn (Function.uncurry fun t x => derivWithin (fun s => φ s x) D t) (D ×ˢ univ) ∧
    ∀ t ∈ D, ∀ x, HasDerivWithinAt (fun s => φ s x) (derivWithin (fun s => φ s x) D t) D t := by
  have d (i : κ) (p : ℝ × (ι → ℂ)) (hp : p ∈ D ×ˢ (a.e i).source) :
      HasDerivWithinAt (fun t => φ t (a.e i p.2))
        (fderivWithin ℝ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
          (D ×ˢ (a.e i).source) p (1,0)) D p.1 := by
    have h := ((reg i).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    exact h.comp_hasDerivWithinAt (s := D) (t := D ×ˢ (a.e i).source) p.1
      (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt)
      (fun _ ht => ⟨ht,hp.2⟩)
  refine ⟨a.time_continuousOn fun i => ?_,fun t ht x => ?_⟩
  · have dom := hd.prod (a.e i).open_source.uniqueDiffOn
    exact (((reg i).continuousOn_fderivWithin dom le_rfl).clm_apply
      (continuousOn_const (c := (1,0)))).congr fun p hp => (d i p hp).derivWithin (hd _ hp.1)
  · have hx := (d (a.index x) (t,a.point x) ⟨ht,a.point_mem x⟩).differentiableWithinAt
    simpa only [point_eq] using hx.hasDerivWithinAt

namespace Potential
open ComplexHessian ComplexCoordinates
open PotentialChart (smooth_complexify)
variable [DecidableEq ι] {a} {u : ℝ → a.Potential} {b : a.Potential}

theorem joint_density (rep : ∀ t ∈ D, b.Represents (u t) (φ t))
    (reg : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) :
    ContinuousOn (Function.uncurry fun t x => Real.exp (b.ratio (u t) x)) (D ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  let U := D ×ˢ (a.e i).source
  have pot : ContDiffOn ℝ 2 (fun z : ℝ × (ι → ℂ) => (u z.1).v i z.2) U := by
    refine ((reg i).add (((b.smooth i).of_le (by norm_num)).comp contDiffOn_snd
      (fun _ hz => hz.2))).congr fun z hz => ?_
    exact sub_eq_iff_eq_add.mp (rep _ hz.1 i _ hz.2)
  have v : ContDiffOn ℝ (0 + 1 + 1) (Function.uncurry fun t => (u t).localPotential i) U :=
    (smooth_complexify pot).of_le (by norm_num)
  have mat : ContinuousOn (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_matrix
    intro j k
    have h := joint_dbar_on (X k) (Y k) (a.e i).open_source v
    exact continuousOn_iff_continuous_domRestrict.mp
      (joint_dz (X j) (Y j) (a.e i).open_source h).continuousOn
  have det := (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn mat
  have base := (b.continuous_density i).comp (continuousOn_snd (s := U)) (fun _ hz => hz.2)
  exact (det.div base (fun _ hz => (b.density_pos i _ hz.2).ne')).congr
    fun _ hz => b.exp_ratio _ hz.2

end Potential
end ComplexCover
end Kahler
