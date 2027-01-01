module

public import Kahler.Energy.CoverAubinDensity
public import Kahler.Pluripotential.ContactDeterminant
import Mathlib.Tactic.Ring

/-! # Trace of the form on the coincidence set

The Poisson equation fixes the trace of Ric(b) + ddᶜP in the metric
u. It does not impose a sign on the form. The determinant estimate
uses positivity only at a point of contact.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Matrix
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) (A ε : ℝ)

def baseForm (i : κ) (y : ι → ℂ) :=
  (A : ℂ) • b.metric i y + (ε : ℂ) • b.chartRicci i y

def contactForm (P : M → ℝ) (i : κ) (y : ι → ℂ) :=
  (A : ℂ) • u.metric i y +
    (ε : ℂ) • (b.chartRicci i y + gram X Y (complexify (P ∘ a.e i)) y)

def detRatio (u : a.Potential) (H : κ → (ι → ℂ) → Matrix ι ι ℂ) (x : M) : ℝ :=
  (H (a.index x) (a.point x)).det.re / (u.metric (a.index x) (a.point x)).det.re

variable {P : M → ℝ} {R : ℝ} {i : κ} {y : ι → ℂ}

theorem contact_trace (hp : a.Twice P)
    (eq : ∀ x, u.laplacian P x = R - (b.frame u x).traceRicci)
    (hy : y ∈ (a.e i).source) :
    ((u.metric i y)⁻¹ * b.contactForm u A ε P i y).trace.re =
      A * Fintype.card ι + ε * R := by
  have e := eq (a.e i y)
  rw [u.laplacian_chart hp hy, b.traceRicci_chart u hy, chartLap] at e
  have hg := isUnit_iff_ne_zero.mpr (u.metric_det_pos hy).ne'
  rw [contactForm, mul_add, Matrix.mul_smul, Matrix.mul_smul, nonsing_inv_mul _ hg,
    mul_add, trace_add, trace_smul, trace_smul, trace_add, trace_one,
    smul_eq_mul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.natCast_re, e]
  ring

theorem contact_average (hn : 0 < Fintype.card ι) (hp : a.Twice P)
    (eq : ∀ x, u.laplacian P x = R - (b.frame u x).traceRicci)
    (hy : y ∈ (a.e i).source) :
    ((u.metric i y)⁻¹ * b.contactForm u A ε P i y).trace.re / Fintype.card ι =
      A + ε * R / Fintype.card ι := by
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  rw [b.contact_trace u A ε hp eq hy, add_div, mul_div_cancel_right₀ _ pos.ne']

theorem contact_det (hn : 0 < Fintype.card ι) (hp : a.Twice P)
    (eq : ∀ x, u.laplacian P x = R - (b.frame u x).traceRicci) (x : M)
    (pos : (b.contactForm u A ε P (a.index x) (a.point x)).PosSemidef) :
    u.detRatio (b.contactForm u A ε P) x ≤ (A + ε * R / Fintype.card ι)^Fintype.card ι := by
  have hy := a.point_mem x
  have e := Contact.det_le (G := u.metric (a.index x) (a.point x)) hn (u.positive _ _ hy) pos
  rw [b.contact_average u A ε hn hp eq hy] at e
  exact e

end Kahler.ComplexCover.Potential
