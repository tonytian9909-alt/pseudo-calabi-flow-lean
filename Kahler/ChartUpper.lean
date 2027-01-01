module

public import Kahler.LocalExtension
public import Kahler.CoverSegment
import Kahler.CoverShift
import Kahler.FormComparison

/-! # Upper Hessian bounds checked in a single chart

A local potential minus a nonnegative multiple of a plurisubharmonic
test has an upper Hessian bound in *every* chart containing the point.
The extension of the scalar outside the chart is immaterial.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Matrix ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (u : a.Potential) {i : κ} {S : Set M}
  {f : (ι → ℂ) → ℝ} {c L p : ℝ}

/-- Transport both the regularity and the inequality on the given set. -/
theorem upper_of_chart (sub : S ⊆ (a.e i).target)
    (reg : ∀ x ∈ S, ContDiffAt ℝ 2 f ((a.e i).symm x))
    (bound : ∀ x ∈ S, let z := (a.e i).symm x
      ((L : ℂ) • u.metric i z - gram X Y (complexify f) z).PosSemidef) :
    a.TwiceOn S (f ∘ (a.e i).symm) ∧ ∀ x ∈ S, u.HessianUpperAt (f ∘ (a.e i).symm) L x := by
  constructor
  · intro j y hy
    exact ((reg _ hy.2).comp y (((a.transition j i y hy.1 (sub hy.2)).restrict_scalars ℝ).of_le
      (by norm_num))).contDiffWithinAt
  · rintro _ hx j y hj rfl
    have mem := sub hx
    have tr : ContDiffAt ℂ 2 (a.tr j i) y := (a.transition j i y hj mem).of_le (by norm_num)
    have smooth : ContDiffAt ℝ 2 (complexify f) (a.tr j i y) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (reg _ hx)
    change ((L : ℂ) • u.metric j y - gram X Y (complexify f ∘ a.tr j i) y).PosSemidef
    rw [u.congruence hj mem, gram_pullback tr smooth]
    have h := (bound _ hx).mul_mul_conjTranspose_same (jac (a.tr j i) y)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h
    exact h

/-- Subtracting a plurisubharmonic test with a nonnegative coefficient
only improves the upper bound. The constant b is an arbitrary gauge. -/
theorem upper_sub_psh (sub : S ⊆ (a.e i).target) (hc : c ≤ L) (hp : 0 ≤ p) (b : ℝ)
    (reg : ∀ x ∈ S, ContDiffAt ℝ 2 f ((a.e i).symm x))
    (psh : ∀ x ∈ S, (gram X Y (complexify f) ((a.e i).symm x)).PosSemidef) :
    let v (x : M) := c * u.v i ((a.e i).symm x) + -p * f ((a.e i).symm x) - b
    a.TwiceOn S v ∧ ∀ x ∈ S, u.HessianUpperAt v L x := by
  let g (z : ι → ℂ) := c * u.v i z + -p * f z - b
  apply u.upper_of_chart (f := g) sub
  · intro x hx
    have mem := (a.e i).map_target (sub hx)
    have hu : ContDiffAt ℝ 2 (u.v i) ((a.e i).symm x) :=
      ((u.smooth i).contDiffAt ((a.e i).open_source.mem_nhds mem)).of_le (by norm_num)
    exact ((contDiffAt_const.mul hu).add (contDiffAt_const.mul (reg x hx))).sub contDiffAt_const
  intro x hx
  have mem := (a.e i).map_target (sub hx)
  apply MatrixCalculus.form_mono _ (u.positive i _ mem).posSemidef hc
  have sm : ContDiffAt ℝ 2 (complexify f) ((a.e i).symm x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (reg x hx)
  unfold g
  rw [gram_complexify_sub_const,gram_real_linear X Y c (-p)
    ((u.smooth_at mem).of_le (by norm_num)) sm,Complex.coe_smul,neg_smul]
  rw [← sub_eq_add_neg,sub_sub_cancel]
  exact (psh _ hx).smul hp

end Kahler.ComplexCover.Potential
