module

public import Kahler.SmoothingScale
public import PCF.W1pEstimate.Static.PressureParts
public import PCF.W1pEstimate.Static.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static tests for approximable or bounded pressure

Cheng–Tian, Lemmas 4.13 and 4.18.

These estimates are elliptic, on **one** slice with finite measure μ.
Use Q = |∇_φ P|², R = 1 + tr_φ ω₀ and F₂ = |∇_φ F|². The exponent in
each output moment of Q and F₂ is p+1, hence the gradient exponent is
2(p+1). The weaker printed exponent in (4.177) follows as well.

Both branches are conditional on spatial testing inequalities spelled out
in PressureTests.lean. In particular the Poisson equation, its geometric
Bochner formula and the integration by parts have to supply those tests.
No assumption about the evolution or about smallness of F is made.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory Set

variable {p K D S V A B δ r r₀ : ℝ} {w : ℝ → ℝ}

/-- A tolerance for Definition 4.3, chosen before the modulus and radius. -/
def tolerance (K D : ℝ) : ℝ := (1/4) / ((16 + D) * K)

theorem tolerance_pos (hK : 2 ≤ K) (hD : 0 ≤ D) : 0 < tolerance K D := by
  have : 0 < K := by linarith
  unfold tolerance
  positivity

/-- One radius suffices for all slices with the same modulus. -/
theorem exists_radius (hK : 2 ≤ K) (hD : 0 ≤ D) (hw : Modulus w) (h₀ : 0 < r₀) :
    ∃ r ∈ Ioo 0 r₀, w r ≤ tolerance K D :=
  hw.radius (tolerance_pos hK hD) h₀

/-- (4.145), with a small extra margin so both weights can be bounded by 2. -/
theorem tolerance_spec (hK : 2 ≤ K) (hD : 0 ≤ D) (hs : 0 ≤ S)
    (h : S ≤ 2 * tolerance K D) :
    3*K/2 ≤ 2*K - (16+D)*K^2*S^2 ∧ K*S^2 ≤ 1/16 := by
  have hk : 0 < K := by linarith
  have h₀ : 1 ≤ (16 + D) * K := by nlinarith
  have h₁ : (16 + D) * K * S ≤ 1/2 := by
    unfold tolerance at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have h₂ : S ≤ 1 := by linarith only [h₁, mul_le_mul_of_nonneg_right h₀ hs]
  have h₃ : (16 + D) * K * S^2 ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hs, h₂]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₃ hk.le]
  · linarith only [h₃, mul_nonneg (mul_nonneg hD hk.le) (sq_nonneg S)]

/-- In the bounded-pressure branch no mollification is needed. -/
def smallWeight (V : ℝ) : ℝ := (1/32) / (1 + V^2)

theorem smallWeight_pos (V : ℝ) : 0 < smallWeight V := by
  unfold smallWeight
  positivity

/-- The first two strict inequalities of (4.197), including V = 0. -/
theorem smallWeight_spec (V : ℝ) :
    smallWeight V * V < 1 ∧ 16 * smallWeight V * V^2 < 1 := by
  have hd := smallWeight_pos V
  have h : smallWeight V * (1 + V^2) = 1/32 := div_mul_cancel₀ _ (by positivity)
  constructor
  · linarith only [h, hd, mul_nonneg hd.le (sq_nonneg (V - 1)), mul_nonneg hd.le (sq_nonneg V)]
  · linarith only [h, hd]

variable {X : Type*} {P Z Q R F₂ : X → ℝ}

def weight (K : ℝ) (Z : X → ℝ) (x : X) : ℝ := Real.exp (K * (Z x)^2)

def weighted (K : ℝ) (Z Q : X → ℝ) (x : X) : ℝ := weight K Z x * Q x

/-- Last condition of (4.197) and the weight comparison after (4.146). -/
theorem weight_bounds (hK : 0 ≤ K) (hS : K*S^2 ≤ 1/16)
    (hz : ∀ x, |Z x| ≤ S) (x : X) :
    1 ≤ weight K Z x ∧ weight K Z x < 2 := by
  have h : K * Z x ^ 2 ≤ 1/16 := by
    rw [← sq_abs (Z x)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz x) 2) hK).trans hS
  have hl := mul_nonneg hK (sq_nonneg (Z x))
  refine ⟨Real.one_le_exp_iff.mpr hl, ?_⟩
  apply (Real.exp_bound_div_one_sub_of_interval hl (by linarith)).trans_lt
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem weight_continuous [TopologicalSpace X] (h : Continuous Z) :
    Continuous (weight K Z) :=
  (continuous_const.mul (h.pow 2)).rexp

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

section
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

/-- (4.121) with explicit coefficients on the two moments. In (4.146)
the coefficient of R contains r⁻², hence that dependence is retained.
The coefficient of the F₂ moment is independent of K and r, as required
when later selecting K in (4.168)–(4.169). Since R ≥ 1, the K/r² term
can also be included in the trace cost of NearTest. -/
theorem near_estimate (hp : 1 < p) (hK : 2 ≤ K) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ S) (hs' : S ≤ 2 * tolerance K D)
    (cz : Continuous Z) (cq : Continuous Q) (cr : Continuous R) (cf : Continuous F₂)
    (hz : ∀ x, |Z x| ≤ S) (hq : ∀ x, 0 ≤ Q x) (hr : ∀ x, 0 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x)
    (test : NearTest μ p K S A B D (weighted K Z Q) (weight K Z) Q R F₂) :
    K * moment μ (p + 1) Q ≤ 4 * cost p (3*A) (1/8) * moment μ (p + 1) R +
      4 * cost p (2*B) (1/8) * moment μ (p + 1) F₂ := by
  have hk : 0 ≤ K := by linarith
  obtain ⟨h₁, h₂⟩ := tolerance_spec hK hD hs hs'
  have hw := weight_bounds hk h₂ hz
  have hw₀ (x : X) := zero_le_one.trans (hw x).1
  have hu (x : X) : 0 ≤ weighted K Z Q x := mul_nonneg (hw₀ x) (hq x)
  have cw := weight_continuous (K := K) cz
  exact (test.reduce hu hw₀ hq hA hB h₁).absorb hp (by positivity) (by positivity)
    (by norm_num) (by linarith) (cw.mul cq) cw cq cr cf hu hq hr hf
    (fun x => (hw x).2.le) (fun x => le_mul_of_one_le_left (hq x) (hw x).1)
    (fun x => mul_le_mul_of_nonneg_right (hw x).2.le (hq x))

end

section
variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

/-- Geometric input at the chosen radius. Given a continuous approximant v,
the mollification must approximate v to within w(r), and the Bochner and
integration-by-parts bounds must hold for the resulting smooth approximant a.
Its derivative bounds can enter the trace coefficient A. -/
def MollifiedTest (μ : Measure X) (p K D A B : ℝ) (w : ℝ → ℝ) (r : ℝ)
    (P Q R F₂ : X → ℝ) : Prop :=
  ∀ v : X → ℝ, Continuous v → (∀ x y, |v x - v y| ≤ w (dist x y)) →
    (∀ x, |P x - v x| < tolerance K D) →
    ∃ a : X → ℝ, Continuous a ∧ (∀ x, |v x - a x| ≤ w r) ∧
      NearTest μ p K (tolerance K D + w r) A B D
        (weighted K (P - a) Q) (weight K (P - a)) Q R F₂

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- Apply Corollary 4.5 before testing. The remaining input concerns
only smooth a with the stated error and derivative bounds. -/
theorem MollifiedTest.of_mollifier (m : GeodesicMollifier X)
    (hK : 2 ≤ K) (hD : 0 ≤ D) (hw : Modulus w) (hr : 0 < r) (hr' : r < m.radius)
    (hv : 0 ≤ V) (hp : ∀ x, |P x| ≤ V)
    (ht : ∀ a : X → ℝ, m.smooth a → Continuous a →
      (∀ x, |P x - a x| < tolerance K D + w r) →
      (∀ x, m.d₁ a x < m.cost V (tolerance K D) / r) →
      (∀ x, m.d₂ a x < m.cost V (tolerance K D) / r^2) →
      NearTest μ p K (tolerance K D + w r) A B D
        (weighted K (P - a) Q) (weight K (P - a)) Q R F₂) :
    MollifiedTest μ p K D A B w r P Q R F₂ := by
  intro v cv mod err
  obtain ⟨a, ha, ca, hv', he, h₁, h₂⟩ :=
    m.from_approximant hw (tolerance_pos hK hD) hv hp cv mod err hr hr'
  exact ⟨a, ca, hv', ht a ha ca he h₁ h₂⟩

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- At one common scale a derivative seminorm vanishing on constants suffices.
No absolute bound on P is needed for this smoothing step. -/
theorem MollifiedTest.of_scale {T : Type*} {val : T → X → ℝ} {d : T → ℝ}
    {s : Kahler.SmoothingScale w δ} (h : s.Smooths val d)
    (ht : ∀ a : T, Continuous (val a) → (∀ x, |P x - val a x| < tolerance K D + s.W s.r) →
      d a < 1/s.r → d a < 1/s.r^2 →
      NearTest μ p K (tolerance K D + s.W s.r) A B D
        (weighted K (P - val a) Q) (weight K (P - val a)) Q R F₂) :
    MollifiedTest μ p K D A B s.W s.r P Q R F₂ := by
  intro v _ mod err
  obtain ⟨a, ca, ha, he, h₁, h₂⟩ := h.from_approximant mod err
  exact ⟨val a, ca, ha, ht a ca he h₁ h₂⟩

/-- Lemma 4.13 from Definition 4.3 and the geometric test. Choose the
radius once by exists_radius, independently of all data on the slice. -/
theorem of_near (hp : 1 < p) (hK : 2 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : Modulus w) (hr₀ : 0 < r) (hr' : w r ≤ tolerance K D)
    (cp : Continuous P) (cq : Continuous Q) (cr : Continuous R) (cf : Continuous F₂)
    (hq : ∀ x, 0 ≤ Q x) (hr : ∀ x, 0 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x)
    (near : Near w (tolerance K D) P) (test : MollifiedTest μ p K D A B w r P Q R F₂) :
    K * moment μ (p + 1) Q ≤ 4 * cost p (3*A) (1/8) * moment μ (p + 1) R +
      4 * cost p (2*B) (1/8) * moment μ (p + 1) F₂ := by
  obtain ⟨v, cv, hv, he⟩ := near
  obtain ⟨a, ca, ha, htest⟩ := test v cv hv he
  refine near_estimate hp hK hD hA hB
    (add_nonneg (tolerance_pos hK hD).le (hw.nonneg r hr₀.le)) (by linarith)
    (cp.sub ca) cq cr cf ?_ hq hr hf htest
  intro x
  exact (abs_sub_le (P x) (v x) (a x)).trans (add_le_add (he x).le (ha x))

end

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

/-- Explicit coefficient after (4.203). -/
def boundedCost (p V A : ℝ) : ℝ :=
  4 * cost p (4*A) (smallWeight V / 8) / smallWeight V

theorem boundedCost_nonneg (hA : 0 ≤ A) : 0 ≤ boundedCost p V A :=
  div_nonneg (mul_nonneg (by norm_num) (cost_nonneg (by positivity)
    (div_pos (smallWeight_pos V) (by norm_num)))) (smallWeight_pos V).le

/-- Lemma 4.18, strong form (4.203). The only small parameter is chosen
from V, the bound on the pressure, independently of the log density. -/
theorem of_bounded (hp : 1 < p) (hA : 0 ≤ A)
    (cp : Continuous P) (cq : Continuous Q) (cr : Continuous R) (cf : Continuous F₂)
    (hv : ∀ x, |P x| ≤ V) (hq : ∀ x, 0 ≤ Q x) (hr : ∀ x, 0 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x)
    (test : BoundedTest μ p (smallWeight V) V A (weighted (smallWeight V) P Q)
      (weight (smallWeight V) P) Q R F₂) :
    moment μ (p + 1) Q ≤
      boundedCost p V A * (moment μ (p + 1) R + moment μ (p + 1) F₂) := by
  have hd := smallWeight_pos V
  obtain ⟨h₁, h₂⟩ := smallWeight_spec V
  have hw := weight_bounds hd.le (by linarith only [h₂] : smallWeight V * V^2 ≤ 1/16) hv
  have hw₀ (x : X) := zero_le_one.trans (hw x).1
  have hu (x : X) : 0 ≤ weighted (smallWeight V) P Q x := mul_nonneg (hw₀ x) (hq x)
  have cw := weight_continuous (K := smallWeight V) cp
  have red := test.reduce hp hA hd h₁.le h₂.le (cw.mul cq) cw cr cf hu hw₀ hq hr hf
  have hy := red.absorb hp (by positivity) (by positivity)
    (by positivity : 0 < smallWeight V / 8) (by linarith)
    (cw.mul cq) cw cq cr cf hu hq hr hf (fun x => (hw x).2.le)
    (fun x => le_mul_of_one_le_left (hq x) (hw x).1)
    (fun x => mul_le_mul_of_nonneg_right (hw x).2.le (hq x))
  unfold boundedCost
  rw [div_mul_eq_mul_div, le_div_iff₀' hd, mul_add]
  exact hy

export Kahler (moment_sq)

/-- (4.177), literally with exponent p+1 on the gradient of P. For the
later application in (4.208) use the stronger of_bounded above. -/
theorem printed_bound {g : X → ℝ} {C : ℝ} (hp : 1 < p)
    (cg : Continuous g) (cr : Continuous R) (hg : ∀ x, 0 ≤ g x)
    (hr : ∀ x, 1 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x)
    (h : moment μ (p + 1) (fun x => g x ^ 2) ≤
      C * (moment μ (p + 1) R + moment μ (p + 1) F₂)) :
    moment μ (p + 1) g ≤
      (C + 1) * (moment μ (p + 1) R + moment μ (p + 1) F₂) := by
  have hp' : 0 ≤ p + 1 := by linarith
  have hi := integrable_pow (μ := μ) cr hp'
  have hj : Integrable (fun x => (g x ^ 2) ^ (p + 1)) μ :=
    integrable_pow (cg.pow 2) hp'
  have hm : moment μ (p + 1) g ≤ moment μ (p + 1) R +
      moment μ (p + 1) (fun x => g x ^ 2) := by
    unfold moment
    rw [← integral_add hi hj]
    apply integral_mono (integrable_pow cg hp') (hi.add hj)
    intro x
    change g x ^ (p + 1) ≤ R x ^ (p + 1) + (g x ^ 2) ^ (p + 1)
    rcases le_total (g x) 1 with hx | hx
    · exact (Real.rpow_le_rpow (hg x) (hx.trans (hr x)) hp').trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (sq_nonneg _) _))
    · exact (Real.rpow_le_rpow (hg x) (by nlinarith : g x ≤ g x ^ 2) hp').trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans (hr x)) _))
  have hF := moment_nonneg μ (p + 1) hf
  linarith only [h, hm, hF]

end PCF.ContinuationEstimates.Static.Pressure
