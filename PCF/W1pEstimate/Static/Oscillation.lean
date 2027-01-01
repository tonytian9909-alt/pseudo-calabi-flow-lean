module

public import Kahler.Subsolution
public import Kahler.Sobolev.UniformSobolev
public import Kahler.Median
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Potential and pressure oscillations from subsolution tests

For the two-sided density bound needed in §4 we can use a median and
Sobolev iteration. For φ use two different Laplacians. For the pressure
use the moving Laplacian on ±P − cφ. This does not treat the more general
density hypotheses of Cheng–Tian Theorem 3.2.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.Static
open Kahler Moser MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {a b : MovingSlice ν}
  {φ P S T L : X → ℝ} {n B c A D U V : ℝ}

/-- The background median works on both sides since the log density is
bounded below. Here S = tr₀ g and T = tr_g g₀. -/
theorem potential_oscillation
    (base : b.volume = ν) (lower : ∀ x, -B ≤ a.F x)
    (fixed : Control b n (1/2) U) (moving : Control a n (Real.exp (-B)/2) V)
    (t₀ : Test b φ (fun x => S x - n)) (t : Test a (-φ) (fun x => T x - n))
    (hs : ∀ x, 0 ≤ S x) (ht : ∀ x, 0 ≤ T x) (x y : X) :
    |φ x - φ y| ≤ U + V := by
  obtain ⟨m, left, right⟩ := exists_median ν t₀.continuous
  have hi := fixed t₀ (fun z => by linarith only [hs z]) (m := m) (by rw [base]; exact left)
  have hμ := half_of_exp_density_lower (μ := a.volume) (ν := ν) a.continuous rfl
    lower (measurableSet_le measurable_const t₀.continuous.measurable) right
  have negMass : Real.exp (-B)/2 ≤ a.volume.real {z | (-φ) z ≤ -m} := by
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hμ
  have lo := moving t (fun z => by linarith only [ht z]) negMass
  simp only [Pi.neg_apply] at lo
  exact abs_sub_le_iff.mpr ⟨by linarith only [hi x, lo y], by linarith only [hi y, lo x]⟩

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure ν] in
/-- An upper bound for P above any median. Subtract cφ from the test
function to cancel the trace in the lower bound for its Laplacian. -/
theorem pressure_above {m : ℝ} (hc : 0 ≤ c)
    (osc : ∀ x y, |φ x - φ y| ≤ A)
    (lap : ∀ x, -(D + c*T x) ≤ L x)
    (test : Test a (fun x => P x - c*φ x) (fun x => L x - c*(n - T x)))
    (control : Control a (D+c*n) (1/2) U)
    (hm : 1/2 ≤ a.volume.real {x | P x ≤ m}) (x : X) :
    P x - m ≤ U + c*A := by
  have mass : 1/2 ≤ a.volume.real {z | P z - c*φ z ≤ m - c*(φ x - A)} := by
    refine hm.trans (measureReal_mono fun y hy => ?_)
    have h : φ x - A ≤ φ y := by linarith only [(abs_le.mp (osc x y)).2]
    exact sub_le_sub hy (mul_le_mul_of_nonneg_left h hc)
  have h := control test (fun z => by linarith only [lap z]) mass x
  linarith only [h]

omit [CompactSpace X] [IsProbabilityMeasure ν] in
/-- The pressure normalization is immaterial. The two tests use the
same level and no modulus of continuity. -/
theorem pressure_oscillation (cp : Continuous P) (hc : 0 ≤ c)
    (osc : ∀ x y, |φ x - φ y| ≤ A)
    (lap : ∀ x, |L x| ≤ D + c*T x)
    (plus : Test a (fun x => P x - c*φ x) (fun x => L x - c*(n - T x)))
    (minus : Test a (fun x => -P x - c*φ x) (fun x => -L x - c*(n - T x)))
    (control : Control a (D+c*n) (1/2) U) (x y : X) :
    |P x - P y| ≤ 2*(U + c*A) := by
  obtain ⟨m, left, right⟩ := exists_median a.volume cp
  have hi := pressure_above hc osc (fun z => (abs_le.mp (lap z)).1) plus control left
  have lo := pressure_above (P := -P) (L := -L) (m := -m) hc osc
    (fun z => neg_le_neg (abs_le.mp (lap z)).2) minus control
    (by simpa only [Pi.neg_apply, neg_le_neg_iff] using right)
  simp only [Pi.neg_apply] at lo
  exact abs_sub_le_iff.mpr ⟨by linarith only [hi x, lo y], by linarith only [hi y, lo x]⟩

/-- The two potential tests make sense for an arbitrary positive perturbation,
without any curvature hypothesis or auxiliary equation. -/
structure PotentialTests (b a : MovingSlice ν) (n : ℝ) (φ S T : X → ℝ) : Prop where
  forward : ∀ x, 0 ≤ S x
  inverse : ∀ x, 0 ≤ T x
  fixed : Test b φ (fun x => S x - n)
  moving : Test a (-φ) (fun x => T x - n)

/-- Only four scalar tests are required. S, T are the two traces, τ is the
trace of the reference Ricci form in the moving metric and R₀ its prescribed
mean scalar curvature. Each Test can be proved from local coordinates. -/
structure OscillationTests (b a : MovingSlice ν) (n c R₀ : ℝ)
    (φ P S T τ : X → ℝ) : Prop where
  forward : ∀ x, 0 ≤ S x
  inverse : ∀ x, 0 ≤ T x
  ricci : ∀ x, |τ x| ≤ c*T x
  pressure : Continuous P
  fixed : Test b φ (fun x => S x - n)
  moving : Test a (-φ) (fun x => T x - n)
  plus : Test a (fun x => P x - c*φ x) (fun x => (R₀ - τ x) - c*(n - T x))
  minus : Test a (fun x => -P x - c*φ x) (fun x => -(R₀ - τ x) - c*(n - T x))

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure ν] in
theorem OscillationTests.potential {R₀ : ℝ} {τ : X → ℝ}
    (t : OscillationTests b a n c R₀ φ P S T τ) : PotentialTests b a n φ S T :=
  ⟨t.forward, t.inverse, t.fixed, t.moving⟩

theorem OscillationTests.estimate {R₀ U₀ U₁ U₂ : ℝ} {τ : X → ℝ}
    (t : OscillationTests b a n c R₀ φ P S T τ)
    (hc : 0 ≤ c) (base : b.volume = ν) (lower : ∀ x, -B ≤ a.F x)
    (fixed : Control b n (1/2) U₀) (moving : Control a n (Real.exp (-B)/2) U₁)
    (pressure : Control a (|R₀| + c*n) (1/2) U₂) (x y : X) :
    |φ x - φ y| ≤ U₀+U₁ ∧ |P x - P y| ≤ 2*(U₂+c*(U₀+U₁)) := by
  have ho := potential_oscillation base lower fixed moving t.fixed t.moving t.forward t.inverse
  exact ⟨ho x y, pressure_oscillation t.pressure hc ho
    (fun z => (abs_sub _ _).trans (add_le_add le_rfl (t.ricci z))) t.plus t.minus pressure x y⟩

section Uniform
variable [ν.IsOpenPosMeasure] {H : Type*} {N : ℕ} {a : H → MovingSlice ν}

/-- Fix the subsolution bound before selecting the volume and scalar. -/
theorem uniform_control (hp : UniformMovingPoincare a) (hs : UniformMovingSobolev N a)
    (B : ℝ) {L α : ℝ} (hl : 0 ≤ L) (hα : 0 < α) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ i, (∀ x, |(a i).F x| ≤ B) → Control (a i) L α U := by
  obtain ⟨K, χ, C, hK, hχ, hC, h⟩ := uniform_poincare_sobolev hp hs B
  refine ⟨upper K χ C L α, (Real.exp_pos _).le, fun i hf => ?_⟩
  let _ := (a i).volume_open_pos
  exact fun {_ _} => Moser.control hK hχ hC hl hα (h i hf).1 (h i hf).2

theorem uniform_potential_oscillation
    (hp : UniformMovingPoincare a) (hs : UniformMovingSobolev N a)
    (o : H) (base : (a o).volume = ν) (zero : ∀ x, (a o).F x = 0) (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, (∀ x, |(a i).F x| ≤ B) →
      ∀ φ S T, PotentialTests (a o) (a i) N φ S T → ∀ x y, |φ x - φ y| ≤ A := by
  obtain ⟨U, hu, fixed⟩ := uniform_control hp hs B (Nat.cast_nonneg N)
    (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨V, hv, moving⟩ := uniform_control hp hs B (Nat.cast_nonneg N)
    (by positivity : 0 < Real.exp (-B)/2)
  refine ⟨U + V, add_nonneg hu hv, fun i hf φ S T h => ?_⟩
  exact potential_oscillation base (fun x => (abs_le.mp (hf x)).1)
    (fixed o (fun x => by rw [zero, abs_zero]; exact hB)) (moving i hf)
    h.fixed h.moving h.forward h.inverse

end Uniform

/-- Uniform oscillation bounds at the density level B. The function
families (including the pressure) and the time window enter only after
the two constants. Include the background as the reference index o. -/
theorem uniform_oscillation [ν.IsOpenPosMeasure] {H : Type*} {N : ℕ}
    {a : H → MovingSlice ν} (hp : UniformMovingPoincare a) (hs : UniformMovingSobolev N a)
    (o : H) (base : (a o).volume = ν) (zero : ∀ x, (a o).F x = 0)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (R₀ : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ i, (∀ x, |(a i).F x| ≤ B) →
      ∀ φ P S T τ, OscillationTests (a o) (a i) N c R₀ φ P S T τ →
        ∀ x y, |φ x - φ y| ≤ A ∧ |P x - P y| ≤ D := by
  obtain ⟨A, ha, bound⟩ := uniform_potential_oscillation hp hs o base zero hB
  obtain ⟨U, hu, pressure⟩ := uniform_control hp hs B
    (by positivity : 0 ≤ |R₀| + c*N) (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨A, 2*(U+c*A), ha, by positivity, ?_⟩
  intro i hf φ P S T τ t
  have osc := bound i hf φ S T t.potential
  exact fun x y => ⟨osc x y, pressure_oscillation t.pressure hc osc
    (fun z => (abs_sub _ _).trans (add_le_add le_rfl (t.ricci z))) t.plus t.minus
    (pressure i hf) x y⟩

/-- The same pressure bound works on a mean-zero slice, as used in the
small-density branch. The background shift of φ may be taken at any point. -/
theorem normalized_of_oscillation (cp : Continuous P) (zero : (∫ x, P x ∂ν) = 0)
    (osc : ∀ x y, |φ x - φ y| ≤ A ∧ |P x - P y| ≤ D)
    (o x : X) : |φ x - φ o| ≤ A ∧ |P x| ≤ D := by
  refine ⟨(osc x o).1, ?_⟩
  simpa only [zero, sub_zero] using
    deviation_le_oscillation (μ := ν) cp (fun i j => (osc i j).2) x

end PCF.ContinuationEstimates.Static
