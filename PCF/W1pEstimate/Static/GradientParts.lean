module

public import Kahler.IntegrationByParts
public import Kahler.IntegralGram
public import PCF.W1pEstimate.Static.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial gradient error terms

Cheng–Tian (4.48)–(4.54) on one slice.

Write e = P − Ṕ, T = n + Δ₀φ, W = exp H, u = W (|∇₀φ|² + K).
Keeping K ≥ 2 controls the negative part of Δ₀φ as a lower-order term.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open MeasureTheory Kahler

variable {u W T e n p S d q : ℝ}

/-- Both signs of Δ₀φ are allowed. The last term is needed when T is
small and e is positive. -/
theorem lap_error (hn : 0 ≤ n) (ht : 0 ≤ T) (hw : 0 ≤ W) (hu : 2*W ≤ u)
    (he : |e| ≤ S) (hp : 1 < p) :
    -(u^(p-1)*(W*e*(T-n))) ≤ S*(u^(p-1)*(W*T)) + n/2*S*u^p := by
  have hs := (abs_nonneg _).trans he
  have h₀ : 0 ≤ u := by linarith
  have a := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (mul_nonneg hw ht)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp he).2 (mul_nonneg hw hn)
  have c := mul_le_mul_of_nonneg_right hu (mul_nonneg hn hs)
  rw [show u^p = u^(p-1)*u by
    rw [← Real.rpow_add_one' h₀ (by linarith : p-1+1 ≠ 0), sub_add_cancel]]
  have h : -(W*e*(T-n)) ≤ S*(W*T) + n/2*S*u := by linarith only [a,b,c]
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg h₀ (p-1))]

/-- d = ⟨∇₀φ,∇₀f⟩ and q = |∇φ f|². Only the comparison
W d² ≤ T q u is used in the two contraction estimates. -/
theorem error_pair (hw : 0 ≤ W) (he : |e| ≤ S) (hd : W*d^2 ≤ T*q*u) :
    (W*e*d)^2 ≤ S^2*(W*T)*(q*u) := by
  have es : e^2 ≤ S^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  have a := mul_le_mul_of_nonneg_left hd (mul_nonneg hw (sq_nonneg e))
  have b := mul_le_mul_of_nonneg_left es (mul_nonneg hw ((mul_nonneg hw (sq_nonneg d)).trans hd))
  linarith only [a,b]

theorem error_du (hu : 0 < u) (hw : 0 ≤ W) (he : |e| ≤ S) (hd : W*d^2 ≤ T*q*u) :
    (u^(p-2)*(W*e*d))^2 ≤ (u^(p-2)*q)*(S^2*(u^(p-1)*(W*T))) := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (error_pair hw he hd) (sq_nonneg _)).trans
  rw [show u^(p-1) = u^(p-2)*u by rw [← Real.rpow_add_one hu.ne']; congr 1; ring]
  exact le_of_eq (by ring)

theorem error_drift (hu : 0 < u) (hw : 0 ≤ W) (he : |e| ≤ S) (hd : W*d^2 ≤ T*q*u) :
    (u^(p-1)*(W*e*d))^2 ≤ (u^(p-1)*(W*T))*(S^2*(u^p*q)) := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (error_pair hw he hd) (sq_nonneg _)).trans
  rw [show u^p = u^(p-1)*u by rw [← Real.rpow_add_one hu.ne', sub_add_cancel]]
  exact le_of_eq (by ring)

section
variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [CompactSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {u W T e q y du drift smooth residual : M → ℝ} {L : ℝ}

/-- Take the flux W e ∇₀φ relative to the moving volume. Its divergence
has three summands. residual and smooth are the background pairings of
∇₀φ with ∇₀e and ∇₀Ṕ, respectively, each already multiplied by W.
du and drift are the unweighted pairings with ∇₀u and ∇₀(H+F).
The two pointwise bounds are metric comparisons before integration. -/
def GradientTest.of_green (hp : 1 < p) (hn : 0 ≤ n)
    (cu : Continuous u) (cw : Continuous W) (ct : Continuous T) (ce : Continuous e)
    (cq : Continuous q) (cy : Continuous y) (cd : Continuous du) (ch : Continuous drift)
    (cs : Continuous smooth) (cr : Continuous residual)
    (hu : ∀ x, 0 < u x) (hw : ∀ x, 0 ≤ W x) (ht : ∀ x, 0 ≤ T x)
    (hq : ∀ x, 0 ≤ q x) (hy : ∀ x, 0 ≤ y x)
    (shift : ∀ x, 2*W x ≤ u x) (he : ∀ x, |e x| ≤ S)
    (hd : ∀ x, W x * du x^2 ≤ T x * q x * u x)
    (hh : ∀ x, W x * drift x^2 ≤ T x * y x * u x)
    (hs : ∀ x, 2*(u x^(p-1)*smooth x) ≤ L*u x^(p-1/2))
    (green : Green μ u (fun x => residual x + W x*e x*(T x-n) + W x*e x*drift x)
      (fun x => W x*e x*du x)) :
    GradientTest n p S L (∫ x, u x^(p-2)*q x ∂μ) (∫ x, u x^(p-1)*(W x*T x) ∂μ)
      (∫ x, u x^p*y x ∂μ) (moment μ (p-1/2) u) (moment μ p u)
      (2*∫ x, u x^(p-1)*(smooth x + residual x) ∂μ) := by
  have hi {f : M → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp (r : ℝ) : Continuous fun x => u x ^ r :=
    cu.rpow_const (fun x => .inl (hu x).ne')
  have iG := hi ((cp (p-2)).mul cq)
  have iM : Integrable (fun x => u x^(p-1)*(W x*T x)) μ := hi ((cp (p-1)).mul (cw.mul ct))
  have iY := hi ((cp p).mul cy)
  have iS : Integrable (fun x => u x^(p-1)*smooth x) μ := hi ((cp (p-1)).mul cs)
  have iR : Integrable (fun x => u x^(p-1)*residual x) μ := hi ((cp (p-1)).mul cr)
  have iL : Integrable (fun x => u x^(p-1)*(W x*e x*(T x-n))) μ := hi ((cp (p-1)).mul ((cw.mul ce).mul (ct.sub (continuous_const (y := n)))))
  have iH : Integrable (fun x => u x^(p-1)*(W x*e x*drift x)) μ := hi ((cp (p-1)).mul ((cw.mul ce).mul ch))
  have hG (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le (p-2)) (hq x)
  have hM (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le (p-1)) (mul_nonneg (hw x) (ht x))
  have hY (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le p) (hy x)
  refine ⟨2*∫ x, u x^(p-1)*smooth x ∂μ, ∫ x, u x^(p-2)*(W x*e x*du x) ∂μ,
    ∫ x, u x^(p-1)*(W x*e x*(T x-n)) ∂μ, ∫ x, u x^(p-1)*(W x*e x*drift x) ∂μ,
    integral_nonneg hG, integral_nonneg hM, integral_nonneg hY, ?_, ?_, ?_, ?_, ?_⟩
  · have g := green.rpow cu hu (p-1)
    simp only [mul_add, show p-1-1 = p-2 by ring] at g ⊢
    have il : Integrable (fun x => u x^(p-1)*residual x + u x^(p-1)*(W x*e x*(T x-n))) μ :=
      iR.add iL
    rw [integral_add il iH, integral_add iR iL] at g
    rw [integral_add iS iR]
    linarith only [g]
  · have h := integral_mono (iS.const_mul 2) ((hi (cp (p-1/2))).const_mul L) hs
    rw [integral_const_mul, integral_const_mul] at h
    exact h
  · have h := integral_gram iG (iM.const_mul (S^2)) (hi ((cp (p-2)).mul ((cw.mul ce).mul cd)))
      hG (fun x => mul_nonneg (sq_nonneg _) (hM x))
      (fun x => error_du (hu x) (hw x) (he x) (hd x))
    rw [integral_const_mul] at h
    exact h
  · have h := integral_mono iL.neg ((iM.const_mul S).add ((hi (cp p)).const_mul (n/2*S)))
      (fun x => lap_error hn (ht x) (hw x) (shift x) (he x) hp)
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rw [integral_neg, integral_add (iM.const_mul S) ((hi (cp p)).const_mul (n/2*S)),
      integral_const_mul, integral_const_mul] at h
    exact h
  · have h := integral_gram iM (iY.const_mul (S^2)) iH hM
      (fun x => mul_nonneg (sq_nonneg _) (hY x))
      (fun x => error_drift (hu x) (hw x) (he x) (hh x))
    rw [integral_const_mul] at h
    exact h

end
end PCF.ContinuationEstimates.Static.Potential
