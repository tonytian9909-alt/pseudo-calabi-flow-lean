module

public import PCF.Continuation.Criterion
public import PCF.Convergence.Limit
import Mathlib.Tactic.Linarith

/-! # Estimates on a common time window

Choose the LCMA constants on an entire density sublevel before choosing
a length or a path. Spend half the waiting time on the moving gradient,
then the other half on the higher estimates.
-/
@[expose] public section
namespace PCF.Flow.CriterionInputs
open Set LCMA

variable {H X : Type*} [PseudoMetricSpace X] {m : Model H X}
  {q : Observables H X} (c : CriterionInputs m)

/-- Moving Lᵖ gradient, fixed W¹ᑫ, C²ᵅ, ellipticity, and all spatial orders. -/
def controlled (c : CriterionInputs m) (q : Observables H X)
    (D W A R : ℝ) (K : ℕ → ℝ) (u : H) : Prop :=
  c.norms.grad c.norms.p u ≤ D ∧ c.norms.background c.norms.q u ≤ W ∧
  c.norms.potential c.norms.α u ≤ A ∧ q.ellipticity u ≤ R ∧ ∀ k, q.size k u ≤ K k

/-- All constants are independent of s, I and the solution. -/
theorem window (tr : TraceEstimate m.toFamily)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (B : ℝ) (hb : 0 ≤ B) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C ∧
      (∀ h, (∀ x, |m.F h x| ≤ B) →
        (∀ x, |m.P h x| ≤ 2*C) ∧ HolderBound β C (m.P h)) ∧
      ∀ L r : ℝ, 0 < r → r < L → ∃ D W A R : ℝ, ∃ K : ℕ → ℝ,
        ∀ φ I, m.Solution φ I → ∀ s, Ico s (s+L) ⊆ I →
        (∀ t ∈ Ico s (s+L), ∀ x, |m.F (φ t) x| ≤ B) →
        ∀ t ∈ Ico (s+r) (s+L), c.controlled q D W A R K (φ t) := by
  obtain ⟨β,C,hβ,lt,hC,pressure⟩ := m.toPressure.estimate tr B hb
  have mod : CommonModulus m.P {h | ∀ x, |m.F h x| ≤ B} :=
    ContinuationEstimates.CommonModulus.of_power hβ hC
      (fun h hf => (pressure h hf).2.continuous hβ) (fun h hf => (pressure h hf).2)
  obtain ⟨δ,hd,gradient⟩ := c.gradientEstimates.gradient B hb
  obtain ⟨w,hw,near⟩ := mod
  refine ⟨β,C,hβ,lt,hC,pressure,fun L r hr hl => ?_⟩
  obtain ⟨D,grad⟩ := gradient w hw L (r/2) (hr.trans hl) (half_pos hr)
  obtain ⟨W,sob⟩ := c.gradientEstimates.comparison B D
  obtain ⟨A,c2⟩ := c.cited.chenHe c.norms.q_gt W
  obtain ⟨R,ell⟩ := high.determinant B A
  choose K all using high.interiorSmoothing B A (L-r/2) (r/2) (by linarith) (half_pos hr)
  refine ⟨D,W,A,R,K,fun φ I sol s sub hf => ?_⟩
  have g := grad φ I sol s sub hf (fun t ht => near δ hd _ (hf t ht))
  have inc : Ico (s+r/2) (s+L) ⊆ Ico s (s+L) :=
    fun _ h => ⟨(le_add_of_nonneg_right (half_pos hr).le).trans h.1, h.2⟩
  have bound := fun t ht => sob (φ t) (hf t (inc ht)) (g t ht)
  intro t ht
  have mid : t ∈ Ico (s+r/2) (s+L) := ⟨by linarith [ht.1], ht.2⟩
  have p := c2 (φ t) (bound t mid)
  refine ⟨g t mid, bound t mid, p, ell _ (hf t (inc mid)) p, fun k => ?_⟩
  have split : s+r/2+(L-r/2) = s+L := by linarith
  apply all k φ I sol (s+r/2) (by rw [split]; exact inc.trans sub)
  · rw [split]
    exact fun u hu => hf u (inc hu)
  · rw [split]
    exact fun u hu => c2 _ (bound u hu)
  · rw [split]
    exact ⟨by linarith [ht.1], ht.2⟩

/-- A single conclusion in the original normalization. The density
bound and the pressure constants work even before the waiting time. -/
def FiniteBounds (c : CriterionInputs m) (q : Observables H X) (φ : ℝ → H) (T : ℝ) : Prop :=
    ExtendsPast m φ T ∧ ∃ B β C : ℝ, 0 ≤ B ∧ 0 < β ∧ β < 1 ∧ 0 ≤ C ∧
      (∀ t ∈ Ico 0 T, (∀ x, |m.F (φ t) x| ≤ B) ∧
        (∀ x, |m.P (φ t) x| ≤ 2*C) ∧ HolderBound β C (m.P (φ t))) ∧
      ∀ r : ℝ, 0 < r → r < T → ∃ D W A R : ℝ, ∃ K : ℕ → ℝ,
        ∀ t ∈ Ico r T, c.controlled q D W A R K (φ t)

/-- Use the same Hölder bound to pass a finite endpoint and to control
the interior. No smooth bound at either endpoint is required. -/
theorem finite (e : Estimates m) (tr : TraceEstimate m.toFamily)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    {φ : ℝ → H} {T : ℝ} (ht : 0 < T) (sol : m.Solution φ (Ico 0 T))
    (init : m.FBound (φ '' Icc 0 (T/2))) :
    c.FiniteBounds q φ T := by
  obtain ⟨B,hb,hf⟩ := e.finite_density ht sol init
  obtain ⟨β,C,hβ,lt,hC,pressure,smooth⟩ := c.window tr high B hb
  have mod : CommonModulus m.P (φ '' Ico 0 T) :=
    ContinuationEstimates.CommonModulus.of_power hβ hC
      (fun h hu => (pressure h (hf h hu)).2.continuous hβ)
      (fun h hu => (pressure h (hf h hu)).2)
  refine ⟨c.extend φ T ht sol ⟨B,hb,hf⟩ mod,B,β,C,hb,hβ,lt,hC,?_,fun r hr hl => ?_⟩
  · intro t ht
    have h := hf _ ⟨t, ht, rfl⟩
    exact ⟨h, pressure _ h⟩
  · obtain ⟨D,W,A,R,K,est⟩ := smooth T r hr hl
    refine ⟨D,W,A,R,K,?_⟩
    simpa only [zero_add] using est φ _ sol 0 (by rw [zero_add])
      (fun t h => hf _ ⟨t, by simpa only [zero_add] using h, rfl⟩)

end PCF.Flow.CriterionInputs
