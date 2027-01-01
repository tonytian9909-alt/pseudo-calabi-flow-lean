module

public import Kahler.IntegrationByParts
public import Kahler.IntegralGram
public import PCF.W1pEstimate.Static.TraceFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three spatial Green tests in Cheng–Tian (4.13)–(4.16)

The first two fluxes are ∇u and ∇F. The third is W times the co-trace
tensor applied to ∇H, with W = exp H. Its divergence is W (wedgeH + A).
-/
public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open MeasureTheory Kahler Kahler.Wedge

private theorem power_step {u : ℝ} (hu : 0 < u) (p : ℝ) :
    u^p = u^(p-1)*u := by
  rw [← Real.rpow_add_one hu.ne', sub_add_cancel]

private theorem first_gram {u X Y J p : ℝ} (hu : 0 < u) (h : J^2 ≤ X*Y) :
    (u^(p-1)*J)^2 ≤ (u^(p-2)*X)*(u^p*Y) := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [power_step hu p, power_step hu (p-1), show p-1-1 = p-2 by ring]
  exact le_of_eq (by ring)

private theorem second_gram {u W T X A Z p : ℝ} (hu : 0 < u) (hw : u = W*T)
    (h : Z^2 ≤ A*(T*X)) :
    (u^(p-2)*(W*Z))^2 ≤ (u^(p-1)*(W*A))*(u^(p-2)*X) := by
  rw [← mul_assoc, mul_pow]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [power_step hu (p-1), show p-1-1 = p-2 by ring, hw]
  exact le_of_eq (by ring)

private theorem test_point {p l C n u W T A D Δu ΔF Λ : ℝ}
    (hu : 0 < u) (hw : u = W*T)
    (h : W * (p*((l-C)*T-l*n)*T - (p+1)*p*ΔF*T - Λ - l*(n-1)*T + l*D) ≤ p*Δu) :
    -p*(u^(p-1)*Δu) ≤ -p*(l-C)*(u^p*T) + (p*l*n + l*(n-1))*u^p +
      (p+1)*p*(u^p*ΔF) + u^(p-1)*(W*(Λ+A)) - u^(p-1)*(W*A) - l*(u^(p-1)*(W*D)) := by
  have e := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.le (p-1))
  rw [power_step hu p, hw]
  rw [hw] at e
  linarith only [e]

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [CompactSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {p l C n : ℝ} {u W T X Y J A Z D Δu ΔF Λ : M → ℝ}

omit [TopologicalSpace M] [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] in
private theorem integrate_test {L P U F H A D : M → ℝ} {a b c d e : ℝ}
    (iL : Integrable L μ) (iP : Integrable P μ) (iU : Integrable U μ)
    (iF : Integrable F μ) (iH : Integrable H μ) (iA : Integrable A μ) (iD : Integrable D μ)
    (h : ∀ x, a*L x ≤ b*P x + c*U x + d*F x + H x - A x - e*D x) :
    a*(∫ x, L x ∂μ) ≤ b*(∫ x, P x ∂μ) + c*(∫ x, U x ∂μ) + d*(∫ x, F x ∂μ) +
      (∫ x, H x ∂μ) - (∫ x, A x ∂μ) - e*(∫ x, D x ∂μ) := by
  have i₁ := (iP.const_mul b).add (iU.const_mul c)
  have i₂ := i₁.add (iF.const_mul d)
  have i₃ := i₂.add iH
  have hi := integral_mono (iL.const_mul a) ((i₃.sub iA).sub (iD.const_mul e)) h
  rw [integral_sub' (i₃.sub iA) (iD.const_mul e), integral_sub' i₃ iA,
    integral_add' i₂ iH, integral_add' i₁ (iF.const_mul d),
    integral_add' (iP.const_mul b) (iU.const_mul c)] at hi
  simpa only [integral_const_mul] using hi

/-- The third Green relation concerns the divergence of the weighted
co-trace flux. X and Y are squared gradient lengths, J their pairing. -/
def Test.of_green
    (cu : Continuous u) (cw : Continuous W) (ct : Continuous T)
    (cx : Continuous X) (cy : Continuous Y) (cj : Continuous J)
    (ca : Continuous A) (cz : Continuous Z) (cd : Continuous D)
    (cl : Continuous Δu) (cf : Continuous ΔF) (cΛ : Continuous Λ)
    (hu : ∀ x, 0 < u x) (hw : ∀ x, 0 ≤ W x) (he : ∀ x, u x = W x*T x)
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ x, 0 ≤ Y x) (ha : ∀ x, 0 ≤ A x) (hd : ∀ x, 0 ≤ D x)
    (hj : ∀ x, J x ^ 2 ≤ X x*Y x) (hz : ∀ x, Z x ^ 2 ≤ A x*(T x*X x))
    (localBound : ∀ x, W x * (p*((l-C)*T x-l*n)*T x - (p+1)*p*ΔF x*T x -
      Λ x - l*(n-1)*T x + l*D x) ≤ p*Δu x)
    (gu : Green μ u Δu X) (gf : Green μ u ΔF J)
    (gw : Green μ u (fun x => W x * (Λ x + A x)) (fun x => W x * Z x)) :
    Test p l C n (mixed μ p u T) (moment μ p u) (mixed μ p u Y) := by
  have hi {f : M → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp (r : ℝ) : Continuous fun x => u x ^ r :=
    cu.rpow_const (fun x => .inl (hu x).ne')
  have iX := hi ((cp (p-2)).mul cx)
  have iY := hi ((cp p).mul cy)
  have iA := hi ((cp (p-1)).mul (cw.mul ca))
  have hX (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le (p-2)) (hx x)
  have hY (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le p) (hy x)
  have hA (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le (p-1)) (mul_nonneg (hw x) (ha x))
  refine ⟨∫ x, u x^(p-2)*X x ∂μ, -(∫ x, u x^(p-1)*J x ∂μ),
    ∫ x, u x^(p-1)*(W x*A x) ∂μ, ∫ x, u x^(p-2)*(W x*Z x) ∂μ,
    ∫ x, u x^(p-1)*(W x*D x) ∂μ, integral_nonneg hX, integral_nonneg hA,
    integral_nonneg (fun x => mul_nonneg (Real.rpow_nonneg (hu x).le (p-1))
      (mul_nonneg (hw x) (hd x))), ?_, ?_, ?_⟩
  · rw [neg_sq]
    exact integral_gram iX iY (hi ((cp (p-1)).mul cj)) hX hY
      (fun x => first_gram (hu x) (hj x))
  · exact integral_gram iA iX (hi ((cp (p-2)).mul (cw.mul cz))) hA hX
      (fun x => second_gram (hu x) (he x) (hz x))
  · have h := integrate_test (μ := μ) (hi ((cp (p-1)).mul cl)) (hi ((cp p).mul ct))
      (hi (cp p)) (hi ((cp p).mul cf)) (hi ((cp (p-1)).mul (cw.mul (cΛ.add ca))))
      iA (hi ((cp (p-1)).mul (cw.mul cd)))
      (fun x => test_point (A := A x) (hu x) (he x) (localBound x))
    simp only [Pi.mul_apply, Pi.add_apply] at h
    rw [gu.rpow cu hu (p-1), gf.rpow cu hu p, gw.rpow cu hu (p-1),
      show p-1-1 = p-2 by ring] at h
    unfold mixed moment
    linarith only [h]

end PCF.ContinuationEstimates.Static.Trace
