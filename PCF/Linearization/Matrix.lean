module

public import Kahler.LinearizedTrace
import Mathlib.Tactic.Linarith

/-! # The pressure and its variation, in fixed coordinates

Chen–Zheng, arXiv:1004.2663v3, (3.6), (5.5)–(5.6), Lemmas 5.5 and 5.9.
P is the complex Hessian of the paper's pressure. Q is the Hessian of
its *negative* first variation. All identities are in arbitrary coordinates.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler.MatrixCalculus Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G H R P S V W Q U : Matrix ι ι ℂ} {m r : ℝ}

/-- The complex Hessian of the pressure satisfies (3.6). -/
def IsPressure (G P R : Matrix ι ι ℂ) (m : ℝ) : Prop :=
  relativeReal G P = relativeReal G R - m

/-- The tensor R − P is held at the unperturbed solution in (5.6). -/
def IsVariation (G P R V Q : Matrix ι ι ℂ) : Prop :=
  relativeReal G Q = relativePair G V (R-P)

theorem IsPressure.constant_trace (h : IsPressure G P R m) :
    relativeReal G (R-P) = m := by
  rw [relativeReal_sub, show relativeReal G P = _ from h, sub_sub_cancel]

/-- Exact form of (5.15) using the two endpoint inverses. -/
theorem IsPressure.difference (p : IsPressure G P R m) (q : IsPressure H S R m)
    (hg : IsUnit G.det) (hh : IsUnit H.det) :
    relativeReal G (P-S) = -(G⁻¹ * (G-H) * H⁻¹ * (R-S)).trace.re := by
  rw [← relativeReal_change hg hh, q.constant_trace, relativeReal_sub, relativeReal_sub]
  unfold IsPressure at p
  linarith only [p]

theorem IsPressure.difference_bound (p : IsPressure G P R m) (q : IsPressure H S R m)
    (hg : IsUnit G.det) (hh : IsUnit H.det) :
    |relativeReal G (P-S)| ≤
      Fintype.card ι * (‖G⁻¹‖ * ‖G-H‖ * ‖H⁻¹‖ * ‖R-S‖) := by
  rw [p.difference q hg hh, abs_neg]
  exact abs_trace_four _ _ _ _

/-- Differentiating (3.6), including the inverse metric in the Ricci trace.
The pressure family need only be differentiable as a matrix of Hessians. -/
theorem IsPressure.variation {g p : ℝ → Matrix ι ι ℂ}
    (h : ∀ᶠ s in 𝓝 r, IsPressure (g s) (p s) R m)
    (dg : HasDerivAt g V r) (dp : HasDerivAt p (-Q) r) (hg : IsUnit (g r).det) :
    IsVariation (g r) (p r) R V Q := by
  have h₁ := relativeReal_deriv dg dp hg
  have h₂ := (relativeReal_deriv dg (hasDerivAt_const r R) hg).sub_const m
  have he := h₁.unique (h₂.congr_of_eventuallyEq h)
  unfold IsVariation
  rw [relativePair_sub]
  have hn : relativeReal (g r) (-Q) = -relativeReal (g r) Q := by
    rw [relativeReal, mul_neg, trace_neg, Complex.neg_re]
    rfl
  have hz : relativeReal (g r) 0 = 0 := by simp [relativeReal]
  rw [hn, hz] at he
  linarith only [he]

/-- Lemma 5.9. The variation of the raised Hessian V already includes
both inverse metric changes. The last term changes the Laplacian of U. -/
theorem IsVariation.difference (a : IsVariation G P R V Q)
    (b : IsVariation H S R W U) (hg : IsUnit G.det) (hh : IsUnit H.det) :
    relativeReal G (Q-U) =
      ((G⁻¹ * V * G⁻¹ - H⁻¹ * W * H⁻¹) * (R-S)).trace.re -
      relativePair G V (P-S) + (G⁻¹ * (G-H) * H⁻¹ * U).trace.re := by
  rw [relativeReal_sub, sub_mul, trace_sub, Complex.sub_re]
  unfold IsVariation relativePair at a b
  rw [a, show R - P = (R-S) - (P-S) from by abel, mul_sub, trace_sub, Complex.sub_re]
  have h := relativeReal_change hg hh U
  unfold relativePair
  linarith only [b, h]

/-- The residual in (5.2) has first component ∂tφ − log det(g) + log det(b) + P.
There is no variation of the reference log density. -/
theorem residual_deriv {g : ℝ → Matrix ι ι ℂ} {u p : ℝ → ℝ} {v q c : ℝ}
    (du : HasDerivAt u v r) (dg : HasDerivAt g V r) (dp : HasDerivAt p (-q) r)
    (hg : (g r).det ∈ Complex.slitPlane) :
    HasDerivAt (fun s => u s - ((Complex.log (g s).det).re - c) + p s)
      (v - relativeReal (g r) V - q) r := by
  rw [sub_eq_add_neg _ q]
  exact (du.sub ((real_log_det_deriv dg hg).sub_const c)).add dp

end PCF.ParabolicTheory
