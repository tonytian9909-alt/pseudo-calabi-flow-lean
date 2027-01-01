module

public import Kahler.IntegrationByParts
public import Kahler.MetricComparison
public import PCF.W1pEstimate.Static.SplitDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Green formulas in Cheng–Tian (4.87) and (4.95)–(4.99)

All integrals use the moving volume. T denotes the forward trace n+Δ₀φ
in the first test. R denotes the inverse trace tr_φ ω₀ in the second.
The fluxes differ because Δ₀P and Δ_φP use different metrics.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open MeasureTheory Kahler

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [CompactSpace M]
  [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {u W T g d y q φ F zu zφ zF Δ₀P : M → ℝ} {p l A B : ℝ}

/-- The flux W∇₀P, W = exp H, has moving-volume divergence
W(Δ₀P + ⟨∇₀(H+F),∇₀P⟩). The extra F comes from the density e^F.
Here zu, zφ and zF are the three background contractions with ∇₀P.
The coefficient 1+2B of the density pairing is independent of λ. -/
def SplitTest.of_green
    (hp : 2 ≤ p) (hl : 0 ≤ l) (hφ : ∀ x, |φ x| ≤ A) (hF : ∀ x, |F x| ≤ B)
    (ct : Continuous T) (cg : Continuous g) (cd : Continuous d) (cy : Continuous y)
    (cq : Continuous q) (cφ : Continuous φ) (cF : Continuous F)
    (czu : Continuous zu) (czφ : Continuous zφ) (czF : Continuous zF) (cl : Continuous Δ₀P)
    (ht : ∀ x, 0 < T x) (hg : ∀ x, 0 ≤ g x) (hd : ∀ x, 0 ≤ d x)
    (hy : ∀ x, 0 ≤ y x) (hq : ∀ x, 0 ≤ q x)
    (hw : ∀ x, W x = Real.exp (-l*φ x + φ x ^ 2 + F x ^ 2))
    (hid : ∀ x, u x = W x * T x)
    (hzu : ∀ x, zu x ^ 2 ≤ T x ^ 2 * (d x * q x))
    (hzφ : ∀ x, zφ x ^ 2 ≤ g x ^ 2 * (T x * q x))
    (hzF : ∀ x, zF x ^ 2 ≤ T x ^ 2 * (y x * q x))
    (green : Green μ u
      (fun x => W x * (Δ₀P x + (2*φ x-l)*zφ x + (1+2*F x)*zF x))
      (fun x => W x * zu x)) :
    SplitTest p (1+2*B) (splitCost l A B) (∫ x, u x ^ (p-2) * d x ∂μ)
      (∫ x, u x ^ p * y x ∂μ) (∫ x, u x ^ p * q x ∂μ)
      (∫ x, u x ^ (p-1) * W x * Δ₀P x ∂μ) (Kahler.moment μ p u) (moment μ (2*p) g) := by
  refine SplitTest.of_continuous hp hl hφ hF ct cg cd cy cq cφ cF czu czφ czF
    (fun x => (ht x).le) hg hd hy hq hw hid hzu hzφ hzF ?_
  have cw : Continuous W := by
    rw [funext hw]
    exact (((continuous_const.mul cφ).add (cφ.pow 2)).add (cF.pow 2)).rexp
  have cu : Continuous u := by rw [funext hid]; exact cw.mul ct
  have hu (x : M) : 0 < u x := by rw [hid, hw]; exact mul_pos (Real.exp_pos _) (ht x)
  have cv := (cu.rpow_const (p := p-1) fun x => .inl (hu x).ne').mul cw
  have ha : Continuous (fun x => 2*φ x-l) := (continuous_const.mul cφ).sub continuous_const
  have hb : Continuous (fun x => 1+2*F x) := continuous_const.add (continuous_const.mul cF)
  have hi {f : M → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := green.rpow cu hu (p-1)
  simp only [show p-1-1 = p-2 by ring, mul_add] at h
  simp only [← mul_assoc] at h
  have i₀ : Integrable (fun x => u x ^ (p-1) * W x * Δ₀P x) μ := hi (cv.mul cl)
  have iφ : Integrable (fun x => u x ^ (p-1) * W x * (2*φ x-l) * zφ x) μ :=
    hi ((cv.mul ha).mul czφ)
  have iF : Integrable (fun x => u x ^ (p-1) * W x * (1+2*F x) * zF x) μ :=
    hi ((cv.mul hb).mul czF)
  have i₁ : Integrable (fun x => u x ^ (p-1) * W x * Δ₀P x +
      u x ^ (p-1) * W x * (2*φ x-l) * zφ x) μ := i₀.add iφ
  rw [integral_add i₁ iF, integral_add i₀ iφ] at h
  linarith only [h]

section Pressure
variable {p S R e d q j u : ℝ}

/-- The u-gradient term in (4.99), before integration. -/
theorem pressure_du_gram (hu : 0 < u) (he : |e| ≤ S) (hj : j^2 ≤ d*q) :
    (u^(p-1)*(e*j))^2 ≤ (u^(p-2)*d)*(S^2*(u^p*q)) := by
  have hs : e^2 ≤ S^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  have h : (u^(p-1))^2 = u^(p-2)*u^p := by
    rw [sq, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  rw [mul_pow, mul_pow, h]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs hj (sq_nonneg j) (sq_nonneg S))
    (by positivity : 0 ≤ u^(p-2)*u^p)).trans ?_
  exact le_of_eq (by ring)

/-- The coefficient in (4.99) depends only on the two curvature bounds. -/
theorem pressure_lap_cost {R₀ τ ric : ℝ} (hr : 0 ≤ R) (ht : |τ| ≤ ric*R) :
    |R₀-τ| ≤ max |R₀| ric * (R+1) := by
  rw [mul_add, mul_one, add_comm (_*R)]
  exact (abs_sub _ _).trans (add_le_add (le_max_left _ _)
    (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)))

end Pressure

variable {R e v ΔP j : M → ℝ} {S L C : ℝ}

/-- The second flux is e∇_φP, with e = P−Ṕ. Its divergence is
q−v+e Δ_φP, where q = |∇_φP|², v = ⟨∇_φP,∇_φṔ⟩. The gradient
contraction j = ⟨∇_φu,∇_φP⟩ occurs with coefficient p, since the
scalar test is uᵖ. Only the smooth pairing uses L = C₇/r. -/
def PressureTest.of_green
    (cu : Continuous u) (cd : Continuous d) (cq : Continuous q) (cr : Continuous R)
    (ce : Continuous e) (cv : Continuous v) (cl : Continuous ΔP) (cj : Continuous j)
    (hu : ∀ x, 0 < u x) (hd : ∀ x, 0 ≤ d x) (hq : ∀ x, 0 ≤ q x)
    (hr : ∀ x, 0 ≤ R x) (he : ∀ x, |e x| ≤ S)
    (hv : ∀ x, v x ^ 2 ≤ q x * (L^2 * R x))
    (hl : ∀ x, |ΔP x| ≤ C * (R x + 1)) (hj : ∀ x, j x ^ 2 ≤ d x * q x)
    (green : Green μ u (fun x => q x - v x + e x * ΔP x) (fun x => e x * j x)) (p : ℝ) :
    PressureTest p S L C (∫ x, u x ^ (p-2) * d x ∂μ) (∫ x, u x ^ p * R x ∂μ)
      (Kahler.moment μ p u) (∫ x, u x ^ p * q x ∂μ) := by
  have hi {f : M → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp (r : ℝ) : Continuous fun x => u x ^ r :=
    cu.rpow_const fun x => .inl (hu x).ne'
  have iQ : Integrable (fun x => u x ^ p * q x) μ := hi ((cp p).mul cq)
  have iv : Integrable (fun x => u x ^ p * v x) μ := hi ((cp p).mul cv)
  have iR : Integrable (fun x => u x ^ p * R x) μ := hi ((cp p).mul cr)
  have iL : Integrable (fun x => u x ^ p * (e x * ΔP x)) μ := hi ((cp p).mul (ce.mul cl))
  have iU := hi (cp p)
  have hG (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le (p-2)) (hd x)
  have hR (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le p) (hr x)
  have hQ (x : M) := mul_nonneg (Real.rpow_nonneg (hu x).le p) (hq x)
  refine ⟨∫ x, u x ^ p * v x ∂μ, ∫ x, u x ^ p * (e x * ΔP x) ∂μ,
    ∫ x, u x ^ (p-1) * (e x * j x) ∂μ, integral_nonneg hG, integral_nonneg hR,
    moment_nonneg _ _ (fun x => (hu x).le), integral_nonneg hQ, ?_, ?_, ?_, ?_⟩
  · have h := green.rpow cu hu p
    simp only [mul_add, mul_sub] at h
    have ih : Integrable (fun x => u x^p*q x - u x^p*v x) μ := iQ.sub iv
    rw [integral_add ih iL, integral_sub iQ iv] at h
    linarith only [h]
  · have h := integral_gram iQ (iR.const_mul (L^2)) iv hQ
      (fun x => mul_nonneg (sq_nonneg _) (hR x)) (fun x => by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left (hv x) (sq_nonneg _)).trans (le_of_eq (by ring)))
    rw [integral_const_mul] at h
    exact h
  · have h := integral_mono iL.neg ((iR.add iU).const_mul (C*S)) (fun x => by
      have b : -(e x * ΔP x) ≤ S * (C * (R x + 1)) := (neg_le_abs (e x * ΔP x)).trans (by
        rw [abs_mul]
        exact mul_le_mul (he x) (hl x) (abs_nonneg _) ((abs_nonneg _).trans (he x)))
      simp only [Pi.neg_apply, Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left b (Real.rpow_nonneg (hu x).le p)])
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rw [integral_neg, integral_const_mul, integral_add iR iU] at h
    exact h
  · have h := integral_gram (hi ((cp (p-2)).mul cd)) (iQ.const_mul (S^2))
      (hi ((cp (p-1)).mul (ce.mul cj))) hG (fun x => mul_nonneg (sq_nonneg _) (hQ x))
      (fun x => pressure_du_gram (hu x) (he x) (hj x))
    rw [integral_const_mul] at h
    exact h


section Frame
open Kahler.Wedge

/-- The five pointwise Gram bounds used by the two Green tests.
In a background unitary frame, w gives the inverse eigenvalues of the
moving metric. No continuity of this choice of frame is required.
The only bound on the mollified differential da is its background
norm bound L. All other hypotheses are identifications of traces or
components of the differentials in the frame. -/
theorem laplacian_grams {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (du dφ dF dP da : ι → E)
    {T R d q y g L zu zφ zF j v : ℝ}
    (ht : T = ∑ i, (w i)⁻¹) (hr : R = ∑ i, w i)
    (hd : d = metric w du du) (hq : q = metric w dP dP) (hy : y = metric w dF dF)
    (hg : g^2 = metric 1 dφ dφ) (ha : metric 1 da da ≤ L^2)
    (hu : zu = metric 1 du dP) (hφ : zφ = metric 1 dφ dP) (hF : zF = metric 1 dF dP)
    (hj : j = metric w du dP) (hv : v = metric w dP da) :
    zu^2 ≤ T^2*(d*q) ∧ zφ^2 ≤ g^2*(T*q) ∧ zF^2 ≤ T^2*(y*q) ∧
    v^2 ≤ q*(L^2*R) ∧ j^2 ≤ d*q := by
  have h1 : ∀ i, 0 < (1 : ι → ℝ) i := fun _ => zero_lt_one
  have hn : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hb : ∀ i, 0 ≤ (1 : ι → ℝ) i := fun _ => zero_le_one
  rw [ht, hr, hd, hq, hy, hg, hu, hφ, hF, hj, hv]
  refine ⟨?_, ?_, ?_, ?_, metric_gram hn du dP⟩
  · simpa only [Pi.one_apply, one_div] using metric_gram_both hb hw du dP
  · simpa only [Pi.one_apply, one_div] using metric_gram_one hb hw dφ dP
  · simpa only [Pi.one_apply, one_div] using metric_gram_both hb hw dF dP
  · have h := metric_gram_one hn h1 dP da
    simp only [Pi.one_apply, div_one] at h
    rw [mul_comm (L^2)]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (Finset.sum_nonneg fun i _ => hn i)) (metric_nonneg hn dP))

end Frame

end PCF.ContinuationEstimates.Static.Potential
