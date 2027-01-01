module

public import Kahler.StrictEnergyGreen
public import Kahler.StrictEnergyDeriv
import Kahler.CoverSegment
import Mathlib.Tactic.Ring

/-! # First and second derivatives of the smooth determinant energy

All pairings in this file use determinant units. A polynomial degree
bound controls differentiation at every parameter, including an
endpoint where positivity need not persist on a common neighborhood.
-/
@[expose] public section
noncomputable section
namespace Kahler.LocalMixed

open ComplexCoordinates ComplexHessian MatrixCalculus Set MeasureTheory Filter
open scoped ComplexOrder ContDiff Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : Set (ι → ℂ)} {u w f g : (ι → ℂ) → ℝ} {s : ℝ}
local notation "E" => (ι → ℂ)

def detPairing (D : Set E) (u f : E → ℝ) : ℝ :=
  ∫ x in D, f x * (form u x).det.re

def affinePath (u w : E → ℝ) (s : ℝ) (x : E) : ℝ := u x + s * w x

omit [DecidableEq ι] in
theorem affinePath_smooth (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    ContDiff ℝ ∞ (affinePath u w t) :=
  hu.add (contDiff_const.mul hw)

theorem form_affinePath (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (t : ℝ) (x : E) :
    form (affinePath u w t) x = form u x + t • form w x := by
  simpa only [form,one_mul,one_smul] using!
    gram_real_linear X Y 1 t (v := u) (w := w) (x := x)
      (contDiff_ofReal (hu.of_le (by simp)).contDiffAt)
      (contDiff_ofReal (hw.of_le (by simp)).contDiffAt)

theorem integrableOn_detPairing (bd : Bornology.IsBounded D) (hu : ContDiff ℝ ∞ u)
    (hf : Continuous f) :
    IntegrableOn (fun x => f x * (form u x).det.re) D := by
  have cf : Continuous (form u) := continuous_iff_continuousAt.mpr fun _ =>
    (contDiff_gram X Y (contDiff_ofReal hu.contDiffAt) (m := 0) (by simp)).continuousAt
  exact ((hf.mul (Complex.continuous_re.comp cf.matrix_det)).continuousOn.integrableOn_compact
    bd.isCompact_closure).mono_set subset_closure

theorem detPairing_hasDerivAt (op : IsOpen D) (bd : Bornology.IsBounded D)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hf : Continuous f) (hg : Continuous g)
    (pos : ∀ x ∈ D, (form (affinePath u w s) x).PosDef) :
    HasDerivAt (fun t => detPairing D (affinePath u w t) (affinePath f g t))
      (∫ x in D, g x * (form (affinePath u w s) x).det.re +
        affinePath f g s x * densityVariation (affinePath u w s) w x) s := by
  apply hasDerivAt_integral_of_polynomial (n := Fintype.card ι + 1)
  · intro x
    obtain ⟨p,deg,ev⟩ := det_pencil_poly (form u x) (form w x)
    open Polynomial in
      refine ⟨(C (f x) + Polynomial.X * C (g x)) * p,?_,fun t => ?_⟩
    · have small : (Polynomial.C (f x) + Polynomial.X * Polynomial.C (g x)).natDegree ≤ 1 :=
        Polynomial.natDegree_add_le _ _ |>.trans (max_le (by simp)
          ((Polynomial.natDegree_mul_C_le _ _).trans (by simp)))
      exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add small deg).trans_eq (add_comm _ _))
    · rw [form_affinePath hu hw,ev]
      simp only [affinePath,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
        Polynomial.eval_X]
  · intro t _
    exact integrableOn_detPairing bd (affinePath_smooth hu hw t)
      (hf.add (continuous_const.mul hg))
  filter_upwards [ae_restrict_mem op.measurableSet] with x hx
  have hm : HasDerivAt (fun t => form (affinePath u w t) x) (form w x) s := by
    simp_rw [form_affinePath hu hw]
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (form w x)).const_add (form u x)
  have hd := det_hasDerivAt hm (pos x hx).det_pos.ne'.isUnit
  have dr : HasDerivAt (fun t => (form (affinePath u w t) x).det.re)
      (densityVariation (affinePath u w s) w x) s := by
    simpa only [Function.comp_def,Complex.reCLM_apply,densityVariation,Complex.mul_re,
      (Complex.pos_iff.mp (pos x hx).det_pos).2.symm,zero_mul,sub_zero] using
       Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  have df : HasDerivAt (fun t => affinePath f g t x) (g x) s := by
    simpa only [affinePath,one_mul] using! ((hasDerivAt_id' s).mul_const (g x)).const_add (f x)
  exact df.mul dr

variable (op : IsOpen D) (bd : Bornology.IsBounded D) (hu : ContDiff ℝ ∞ u)
  (hw : ContDiff ℝ ∞ w) (sub : tsupport w ⊆ D)
  (pos : ∀ x ∈ D, (form (affinePath u w s) x).PosDef)

include op bd hu hw sub pos

theorem selfPairing_hasDerivAt :
    HasDerivAt (fun t => detPairing D (affinePath u w t) (affinePath u w t))
      (((Fintype.card ι : ℝ)+1) * detPairing D (affinePath u w s) w) s := by
  have cp : HasCompactSupport w :=
    bd.isCompact_closure.of_isClosed_subset (isClosed_tsupport w) (sub.trans subset_closure)
  have p := affinePath_smooth hu hw s
  have ps := (p.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).contDiffOn (s := D)
  have ws := (hw.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn (s := D)
  have h := detPairing_hasDerivAt op bd hu hw hu.continuous hw.continuous pos
  rw [integral_add (integrableOn_detPairing bd p hw.continuous)
      (integrable_variation (volume : Measure E) op ps pos ws cp sub),
    integral_variation (volume : Measure E) op ps pos ws cp sub] at h
  rw [add_mul,one_mul,add_comm]
  exact h

theorem speedPairing_hasDerivAt :
    HasDerivAt (fun t => detPairing D (affinePath u w t) w)
        (∫ x in D, w x * densityVariation (affinePath u w s) w x) s ∧
      (∫ x in D, w x * densityVariation (affinePath u w s) w x) ≤ 0 := by
  have cp : HasCompactSupport w :=
    bd.isCompact_closure.of_isClosed_subset (isClosed_tsupport w) (sub.trans subset_closure)
  have p := ((affinePath_smooth hu hw s).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).contDiffOn (s := D)
  have ws := (hw.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn (s := D)
  refine ⟨?_,integral_variation_nonpos (volume : Measure E) op p pos ws cp sub⟩
  have h := detPairing_hasDerivAt op bd hu hw hw.continuous (g := fun _ => 0) continuous_const pos
  have eq (t : ℝ) : affinePath w (fun _ => 0) t = w := by ext; simp [affinePath]
  simpa only [eq,zero_mul,zero_add] using h

end Kahler.LocalMixed
