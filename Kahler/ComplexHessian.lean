module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Complex derivatives of a local potential

All coordinate directions are constant in the chart. Derivatives are
real Fréchet derivatives throughout, so no holomorphicity assumption on
the potential or on its first derivatives is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexHessian
open Filter
open scoped ComplexConjugate Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u v : E → ℂ} {m n : WithTop ℕ∞}

section Direction
variable (X Y U V : E)

def dz (f : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ f x X - Complex.I * fderiv ℝ f x Y) / 2

def dbar (f : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ f x X + Complex.I * fderiv ℝ f x Y) / 2

theorem dz_congr (h : u =ᶠ[𝓝 x] v) : dz X Y u x = dz X Y v x := by
  rw [dz, dz, h.fderiv_eq]

theorem dbar_congr (h : u =ᶠ[𝓝 x] v) : dbar X Y u x = dbar X Y v x := by
  rw [dbar, dbar, h.fderiv_eq]

theorem contDiff_dz (h : ContDiffAt ℝ n u x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (dz X Y u) x := by
  have d := h.fderiv_right hm
  exact ((d.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _

theorem contDiff_dbar (h : ContDiffAt ℝ n u x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (dbar X Y u) x := by
  have d := h.fderiv_right hm
  exact ((d.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _

def dir (s : ℂ) (f : E → ℂ) (x : E) : ℂ :=
  (2:ℂ)⁻¹ * (fderiv ℝ f x X + s * fderiv ℝ f x Y)

theorem dz_eq : dz X Y = dir X Y (-Complex.I) := by
  funext f x
  unfold dz dir
  ring

theorem dbar_eq : dbar X Y = dir X Y Complex.I := by
  funext f x
  unfold dbar dir
  ring

private theorem fderiv_dir (s : ℂ) (h : ContDiffAt ℝ 2 u x) (w : E) :
    fderiv ℝ (dir X Y s u) x w =
      (2:ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) x w X + s * fderiv ℝ (fderiv ℝ u) x w Y) := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx := d.clm_apply (differentiableAt_const X)
  have hy := d.clm_apply (differentiableAt_const Y)
  unfold dir
  rw [fderiv_const_mul (hx.fun_add (hy.const_mul s)) _, fderiv_fun_add hx (hy.const_mul s),
    fderiv_const_mul hy, fderiv_clm_apply d (differentiableAt_const X),
    fderiv_clm_apply d (differentiableAt_const Y)]
  simp [mul_add]

private theorem commute (s t : ℂ) (h : ContDiffAt ℝ 2 u x) :
    dir X Y s (dir U V t u) x = dir U V t (dir X Y s u) x := by
  have hs := h.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [dir]
  conv_rhs => rw [dir]
  simp_rw [fderiv_dir _ _ _ h]
  rw [hs X U, hs X V, hs Y U, hs Y V]
  ring

theorem dz_dz (h : ContDiffAt ℝ 2 u x) :
    dz X Y (dz U V u) x = dz U V (dz X Y u) x := by
  rw [dz_eq, dz_eq]
  exact commute _ _ _ _ _ _ h

theorem dz_dbar (h : ContDiffAt ℝ 2 u x) :
    dz X Y (dbar U V u) x = dbar U V (dz X Y u) x := by
  rw [dz_eq, dbar_eq]
  exact commute _ _ _ _ _ _ h

theorem dbar_dbar (h : ContDiffAt ℝ 2 u x) :
    dbar X Y (dbar U V u) x = dbar U V (dbar X Y u) x := by
  rw [dbar_eq, dbar_eq]
  exact commute _ _ _ _ _ _ h

private theorem conj_deriv (h : DifferentiableAt ℝ u x) (w : E) :
    fderiv ℝ (fun y => conj (u y)) x w = conj (fderiv ℝ u x w) := by
  have e := (Complex.conjCLE.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.conjCLE ∘ u) x w = _
  rw [e]
  rfl

theorem conj_dz (h : DifferentiableAt ℝ u x) :
    conj (dz X Y u x) = dbar X Y (fun y => conj (u y)) x := by
  simp [dz, dbar, conj_deriv h, map_ofNat]

theorem conj_dbar (h : DifferentiableAt ℝ u x) :
    conj (dbar X Y u x) = dz X Y (fun y => conj (u y)) x := by
  simp [dz, dbar, conj_deriv h, map_ofNat, sub_eq_add_neg]

/-- Complex conjugation exchanges the two indices. The two functions
need only agree up to conjugation in a neighborhood. -/
theorem conj_dz_dbar (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : (fun y => conj (u y)) =ᶠ[𝓝 x] v) :
    conj (dz X Y (dbar U V u) x) = dz U V (dbar X Y v) x := by
  rw [conj_dz X Y ((contDiff_dbar U V hu (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    dz_dbar _ _ _ _ hv]
  apply dbar_congr
  filter_upwards [hu.eventually (by simp), he.eventuallyEq_nhds] with y hy hy'
  exact (conj_dbar U V (hy.differentiableAt (by norm_num))).trans (dz_congr _ _ hy')

end Direction

theorem contDiff_ofReal {f : E → ℝ} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

section Potential
variable (X Y : ι → E)

/-- Complex Hessian in the fixed coordinate chart. -/
def metric (u : E → ℂ) (i j : ι) : E → ℂ :=
  dz (X i) (Y i) (dbar (X j) (Y j) u)

def third (u : E → ℂ) (x : E) (k i j : ι) : ℂ :=
  dz (X k) (Y k) (metric X Y u i j) x

def fourth (u : E → ℂ) (x : E) (k i : ι) : ℝ :=
  (dz (X k) (Y k) (dbar (X k) (Y k) (metric X Y u i i)) x).re

theorem contDiff_metric (hu : ContDiffAt ℝ n u x) (hm : m+2 ≤ n) (i j : ι) :
    ContDiffAt ℝ m (metric X Y u i j) x := by
  rw [show m+2 = m+1+1 by rw [add_assoc, one_add_one_eq_two]] at hm
  exact contDiff_dz _ _ (contDiff_dbar _ _ hu hm) le_rfl

/-- Kähler symmetry for the first derivatives of the metric. -/
theorem symm (hu : ContDiffAt ℝ 3 u x) (k i j : ι) :
    third X Y u x k i j = third X Y u x i k j :=
  dz_dz _ _ _ _ (contDiff_dbar (X j) (Y j) hu (by norm_num))

theorem symm_bar (hu : ContDiffAt ℝ 3 u x) (k i j : ι) :
    dbar (X k) (Y k) (metric X Y u i j) x = dbar (X j) (Y j) (metric X Y u i k) x := by
  unfold metric
  rw [← dz_dbar (X i) (Y i) (X k) (Y k) (contDiff_dbar _ _ hu (by norm_num)),
    ← dz_dbar (X i) (Y i) (X j) (Y j) (contDiff_dbar _ _ hu (by norm_num))]
  apply dz_congr
  filter_upwards [hu.eventually (by simp)] with y hy
  exact dbar_dbar _ _ _ _ (hy.of_le (by norm_num))

theorem mixed_complex (hu : ContDiffAt ℝ 4 u x) (k i : ι) :
    dz (X k) (Y k) (dbar (X k) (Y k) (metric X Y u i i)) x =
    dz (X i) (Y i) (dbar (X i) (Y i) (metric X Y u k k)) x := by
  have he : dbar (X k) (Y k) (metric X Y u i i) =ᶠ[𝓝 x]
      dbar (X i) (Y i) (metric X Y u i k) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact symm_bar X Y (hy.of_le (by norm_num)) k i i
  rw [dz_congr _ _ he, dz_dbar _ _ _ _ (contDiff_metric X Y hu (by norm_num) i k),
    dz_dbar _ _ _ _ (contDiff_metric X Y hu (by norm_num) k k)]
  apply dbar_congr
  filter_upwards [hu.eventually (by simp)] with y hy
  exact symm X Y (hy.of_le (by norm_num)) k i k

/-- The diagonal mixed derivatives needed for the inverse-trace identity. -/
theorem mixed (hu : ContDiffAt ℝ 4 u x) (k i : ι) :
    fourth X Y u x k i = fourth X Y u x i k :=
  congrArg Complex.re (mixed_complex X Y hu k i)

/-- A real local potential yields a Hermitian matrix. -/
theorem conj_metric (hu : ContDiffAt ℝ 2 u x) (hr : ∀ y, conj (u y) = u y) (i j : ι) :
    conj (metric X Y u i j x) = metric X Y u j i x :=
  conj_dz_dbar _ _ _ _ hu hu (Eventually.of_forall hr)

theorem conj_third (hu : ContDiffAt ℝ 3 u x) (hr : ∀ y, conj (u y) = u y) (k i j : ι) :
    conj (third X Y u x k i j) = dbar (X k) (Y k) (metric X Y u j i) x := by
  have h := (contDiff_metric X Y hu (m := 1) (by norm_num) i j).differentiableAt one_ne_zero
  rw [third, conj_dz _ _ h]
  apply dbar_congr
  filter_upwards [hu.eventually (by simp)] with y hy
  exact conj_metric X Y (hy.of_le (by norm_num)) hr i j

/-- For a real potential taking the real part in fourth loses nothing. -/
theorem coe_fourth (hu : ContDiffAt ℝ 4 u x) (hr : ∀ y, conj (u y) = u y) (k i : ι) :
    (fourth X Y u x k i : ℂ) =
      dz (X k) (Y k) (dbar (X k) (Y k) (metric X Y u i i)) x := by
  have h := contDiff_metric X Y hu (m := 2) (by norm_num) i i
  apply Complex.conj_eq_iff_re.mp
  apply conj_dz_dbar _ _ _ _ h h
  filter_upwards [hu.eventually (by simp)] with y hy
  exact conj_metric X Y (hy.of_le (by norm_num)) hr i i

end Potential
end Kahler.ComplexHessian
