module

public import PCF.LCMA.HeatAverage
public import PCF.LCMA.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choosing both radii in the uniform ball comparison

A single inner radius works for every outer radius R. The rough
comparison uses a second truncation at K(R), before applying Harnack
at radius K(R) + A. Only the thresholds for the two barriers shrink.
-/
@[expose] public section
namespace PCF.LCMA

variable {X H : Type*} [MetricSpace X]

/-- The barrier threshold may depend on the truncation height.
The constant in (3.61) and Claim 3.24 may not. The threshold can be
reduced to 1/2 for the drift range a ≤ 2r. Harnack holds up to 1. -/
def UniformHeat (d : Family H X) (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ P half : H → ℝ → Markov X,
    (∀ h, (∀ x, |d.F h x| ≤ B) → HeatDistance (δ h) 1) ∧
    (∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 < M ∧ ∀ h, (∀ x, |d.F h x| ≤ B) →
      HeatHarnack (δ h) (half h) (P h) 1 R M) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 1 ≤ A → ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) →
        ∃ b : HeatBarrier (δ h) (P h) A T, b.d + b.e ≤ D / A

variable {δ : H → ℝ → X → X → ℝ} {d : Family H X} {B : ℝ}

private def HeatBarrier.shrink {dist : ℝ → X → X → ℝ} {P : ℝ → Markov X}
    {A S T : ℝ} (b : HeatBarrier dist P A T) (hs : S ≤ T) : HeatBarrier dist P A S where
  pos := b.pos
  u := b.u
  d := b.d
  e := b.e
  error := b.error
  range r hr h := b.range r hr (h.trans hs)
  lower r hr h := b.lower r hr (h.trans hs)
  center r hr h := b.center r hr (h.trans hs)
  drift r hr h := b.drift r hr (h.trans hs)

private theorem harnack_small {M D z : ℝ} (hm : 0 < M) (hd : 0 ≤ D)
    (bound : z ≤ D / (1 + 2 * M * D)) : M * z < 1/2 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound hm.le)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

/-- Claim 3.25. The combined bound on centre and drift gives a bound
of 2D/K for the doubled range of scales. The height K and the barrier
threshold are chosen uniformly before the member of the family. -/
theorem UniformHeat.rough [Nonempty X] (heat : UniformHeat d B δ) :
    ∀ R : ℝ, 1 ≤ R → ∃ K T : ℝ, 1 ≤ K ∧ 0 < T ∧ T ≤ 1 ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T →
        ∀ t, 0 < t → t ≤ 1 → t ≤ 2*r → ∀ x y, δ h t x y < R → δ h r x y < K := by
  obtain ⟨P,half,dist,harnack,D,hd,barrier⟩ := heat
  intro R hr
  obtain ⟨M,hm,near⟩ := harnack R hr
  let K := 1 + 2 * M * (2 * D)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨T,ht,ht₁,large⟩ := barrier K hk
  refine ⟨K,T,hk,ht,ht₁,?_⟩
  intro h hf r rp rt t tp t₁ tr x y close
  obtain ⟨b,eb⟩ := large h hf
  apply b.rough_of_ratio (dist h hf) ht₁ rp rt tp t₁ tr le_rfl (near h hf) hm.le _ close
  apply harnack_small hm (by positivity : 0 ≤ 2 * D)
  change b.d + b.e * 2 ≤ 2 * D / K
  rw [mul_div_assoc]
  linarith only [eb, b.center_nonneg ht]

theorem UniformHeat.scales [Nonempty X] (heat : UniformHeat d B δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∃ T g C : ℝ, 0 < T ∧ 0 < g ∧ 0 ≤ C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → HeatGain (δ h) A R T g C := by
  obtain ⟨P,half,dist,harnack,D,hd,barrier⟩ := heat
  let A := 1 + 16 * D
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  obtain ⟨T,ht,ht₁,small⟩ := barrier A ha
  refine ⟨A,ha,?_⟩
  intro R hr
  obtain ⟨M,hm,near⟩ := harnack R hr
  let K := 1 + 2 * M * D
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨S,hs,_,large⟩ := barrier K hk
  obtain ⟨N,hn,far⟩ := harnack (K + A) (by linarith only [hk, ha])
  refine ⟨min T S,(1/8)/N,4*D,lt_min ht hs,by positivity,by positivity,?_⟩
  intro h hf
  obtain ⟨b,eb⟩ := small h hf
  obtain ⟨w,ew⟩ := large h hf
  have hA := zero_lt_one.trans_le ha
  have e := harnack_small hm hd ew
  have tt : min T S ≤ 1 := (min_le_left _ _).trans ht₁
  apply HeatData.gain
  refine HeatData.of_barriers (half := half h) ((dist h hf).shrink tt)
    (b.shrink (min_le_left _ _)) (w.shrink (min_le_right _ _))
    (fun r h₁ h₂ => near h hf r h₁ (h₂.trans tt))
    (fun r h₁ h₂ => far h hf r h₁ (h₂.trans tt))
    hm.le hn e ?_ (mul_div_cancel₀ _ hn.ne').le ?_
  · refine eb.trans ((div_le_iff₀ hA).mpr ?_)
    unfold A
    linarith
  · have ed := eb.trans (div_le_self hd ha)
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (b.center_nonneg ht)).trans ed) (by norm_num)

end PCF.LCMA
