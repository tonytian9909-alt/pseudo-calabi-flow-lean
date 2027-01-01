module

public import Kahler.Bochner
public import Kahler.Wedge
public import PCF.W1pEstimate.Static.PressureBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pressure Hessian in a unitary frame

Cheng–Tian (4.122)–(4.130) and (4.178)–(4.185).

In normal coordinates let v be the components of ∂P in a radially
parallel unitary frame. The moving metric identifies covectors with
vectors in Ricci contractions. Here Δ denotes the real Euclidean
Laplacian on the components, while Local.lap denotes Δ/4 on functions.
The signed density contraction stays intact until integration by parts.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler Kahler.Local Laplacian
open scoped RealInnerProductSpace

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : E} {C : ℝ} {w : ι → ℝ}

/-- The two factors wᵢ are needed when evaluating Ric₀ on the moving
dual of the pressure gradient. No constant depends on the smoothing
radius. pᵢ are the gradient components in the background diagonal frame. -/
theorem ricci_bound {u ric₀ : V} {p : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc : 0 ≤ C) (hq : ‖u‖^2 = ∑ i, w i * p i^2)
    (hr : -C * (∑ i, w i^2 * p i^2) ≤ ⟪u, ric₀⟫) :
    -(C * (1 + Wedge.trace w) * ‖u‖^2) ≤ ⟪u, ric₀⟫ := by
  have h := Wedge.contract_nonneg hw (f := fun i => p i^2) (fun i => sq_nonneg _)
  rw [Wedge.contract_eq, ← hq] at h
  linarith only [hr, mul_nonneg hc h, mul_nonneg hc (sq_nonneg ‖u‖)]

/-- The signed term in the two tests. hessF is the raised complex
Hessian of the log density applied to the moving dual of ∂P. -/
def signedRicci (u gradLap hessF : V) : ℝ := 2*⟪u, gradLap⟫ - ⟪u, hessF⟫

/-- The geometric differential input is the commutator on ∂P. The
Ricci change, the background Ricci bound and the metric comparison
are separate. Both weighted Hessian contractions are computed by Lean. -/
theorem Bochner.of_frame (b : UnitaryFrame ι E V) {v : E → V} {z : E → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hz : ContDiffAt ℝ 2 z x) (K : ℝ)
    {gradLap ric ric₀ hessF : V} {p : ι → ℝ}
    (commute : Δ v x = (4:ℝ) • gradLap + (2:ℝ) • ric)
    (change : ric = ric₀ - hessF)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ C)
    (hq : ‖v x‖^2 = ∑ i, w i * p i^2)
    (hr : -C * (∑ i, w i^2 * p i^2) ≤ ⟪v x, ric₀⟫) :
    Bochner K (z x) (pair b.basis z z x) (lap z x) (‖v x‖^2)
      (b.energy v false x) (1 + Wedge.trace w) C (signedRicci (v x) gradLap hessF)
      (lap (fun y => Real.exp (K*z y^2) * ‖v y‖^2) x / Real.exp (K*z x^2)) := by
  have cross (hol : Bool) :
      (2*K*z x * b.cross v z hol x)^2 ≤
      (4*K^2*z x^2*pair b.basis z z x * ‖v x‖^2) * b.energy v hol x := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (b.cross_sq_le v z hol x) (sq_nonneg (2*K*z x))).trans
    exact le_of_eq (by ring)
  refine ⟨b.energy v true x, _, _, b.energy_nonneg v true x, b.energy_nonneg v false x,
    cross true, cross false, ?_⟩
  rw [b.bochner v z hv hz K, commute, change, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_sub_right]
  unfold signedRicci
  linarith only [ricci_bound hw hc hq hr]

variable {P a : E → ℝ} {Q H R J L S K r C₁ C₂ D : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Expand the shifted gradient in a paired basis before applying (4.128). -/
theorem shifted_gradient_of_frame (b : OrthonormalBasis ι ℝ E)
    (hp : DifferentiableAt ℝ P x) (ha : DifferentiableAt ℝ a x)
    (hq : pair b P P x = Q) (hm : pair b a a x ≤ (C₁/r)^2*R) :
    3/4*Q - 3*(C₁/r)^2*R ≤ pair b (P-a) (P-a) x := by
  rw [← hq]
  refine shifted_gradient (pair_self_nonneg b P x) (pair_self_nonneg b a x)
    (pair_sq_le b P a x) ?_ hm
  unfold pair
  rw [fderiv_sub hp ha]
  simp [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_comm (fderiv ℝ a x _ : ℝ) (fderiv ℝ P x _ : ℝ)]
  ring

/-- Keep both smoothing costs separate from the coefficient of Q².
The two geometric bounds on a come from converting the background
gradient and Hessian bounds, respectively, to the moving metric. -/
theorem Bochner.near_of_mollifier (b : OrthonormalBasis ι ℝ E)
    (h : Bochner K ((P-a) x) (pair b (P-a) (P-a) x) (lap (P-a) x) Q H R C J L)
    (hp : ContDiffAt ℝ 2 P x) (ha : ContDiffAt ℝ 2 a x)
    (hq : pair b P P x = Q) (hk : 0 ≤ K) (hs : |P x - a x| ≤ S)
    (hP : |lap P x| ≤ D*R)
    (h₁ : pair b a a x ≤ (C₁/r)^2*R) (h₂ : |lap a x| ≤ C₂/r^2*R)
    (hsmall : K*S^2 ≤ 1/16) :
    (3*K/2 - 16*K^2*S^2)*Q^2 + 3/4*H + J -
      (C + 6*K*(C₁/r)^2 + 2*K*S*(D + C₂/r^2))*R*Q ≤ L := by
  have hgrad := shifted_gradient_of_frame b (hp.differentiableAt (by norm_num))
    (ha.differentiableAt (by norm_num)) hq h₁
  have hd : |lap (P-a) x| ≤ (D + C₂/r^2)*R := by
    rw [lap, hp.laplacian_sub ha, sub_div, add_mul]
    exact (abs_sub _ _).trans (add_le_add hP h₂)
  exact h.near hk (pair_self_nonneg b _ x) ((pair_self_nonneg b P x).trans_eq hq) hs hd
    ((pair_self_nonneg b a x).trans h₁) hgrad hsmall

end PCF.ContinuationEstimates.Static.Pressure
