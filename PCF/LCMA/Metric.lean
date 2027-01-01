module

public import PCF.LCMA.Rough
public import PCF.LCMA.Drop
public import PCF.LCMA.ScaleContraction
public import Kahler.TraceDomination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The lower auxiliary metric estimate in Tian–Zheng, Lemma 2.2

The entire argument is static. The comparison applies to any solution
at the requested scale. No regular dependence of the family on t is used.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Oscillation is independent of the additive constant in the potential. -/
def PotentialOscillation (b : a.Potential) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧ ∀ u : a.Potential, (∀ x, |b.ratio u x| ≤ B) →
    ∀ φ : X → ℝ, b.Represents u φ → ∀ x y, |φ x - φ y| ≤ A

/-- Equation (2.7). The order of `Represents` means φ − ψ = −t f. -/
def ImplicitSolvableAt (g : b.SameClass) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ v : a.Potential, v.Represents g.val (fun x => -t * b.ratio v x)

/-- Only the lower comparison in (2.9b) is used in Claim 4.7.
The exponent and constant are chosen before the metric and step. -/
def LowerMetric (b : a.Potential) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ η c : ℝ, 0 < η ∧ η < 1 ∧ 0 < c ∧
    ∀ g : b.SameClass, ImplicitSolvableAt g → (∀ x, |b.ratio g.val x| ≤ B) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ v : a.Potential, v.Represents g.val (fun x => -t * b.ratio v x) →
        ∀ i y, y ∈ (a.e i).source →
          (v.metric i y - ((c * t ^ (1 - η) : ℝ) : ℂ) • b.metric i y).PosSemidef

variable [CompactSpace X]

/-- Estimate (2.23) with a possibly smaller exponent. -/
theorem trace_power (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (B : ℝ) (hb : 0 ≤ B) :
    ∃ η D : ℝ, 0 < η ∧ η < 1 ∧ 0 < D ∧
      ∀ g : b.SameClass, (∀ x, |b.ratio g.val x| ≤ B) → ∀ w : ℝ → a.Potential,
        (∀ t, 0 < t → t ≤ 1 → (w t).Represents g.val (fun x => -t * b.ratio (w t) x)) →
        ∀ t, 0 < t → t ≤ 1 → ∀ x, t * Wedge.trace (b.frame (w t) x).w ≤ D * t ^ η := by
  obtain ⟨A,ha,oscill⟩ := osc B hb
  obtain ⟨C,hc,initial⟩ := rough b hn B A hb ha
  have nn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  obtain ⟨δ,q,hd,hq,hq₁,small,hk⟩ := Averaging.parameters hb hc nn
  obtain ⟨η,hη,hη₁,improve⟩ := Averaging.power_of_drop (X := X) hd hq hq₁ hk B
  refine ⟨η,2*C,hη,hη₁,by positivity,?_⟩
  intro g hf w step
  obtain ⟨φ,hφ⟩ := g.property
  have oscφ := oscill g.val hf φ hφ
  have tests := fun t ht ht₁ => initial g.val (w t) φ hφ
    (fun x y => (le_abs_self _).trans (oscφ x y)) hf t ht ht₁ (step t ht ht₁)
  let f := fun t => b.ratio (w t)
  let S := fun t x => t * Wedge.trace (b.frame (w t) x).w
  have pos : ∀ t, 0 < t → t ≤ 1 → ∀ x, 0 < S t x :=
    fun t ht _ x => mul_pos ht (b.frame_trace_pos _ hn x)
  have bound : ∀ t, 0 < t → t ≤ 1 → ∀ x, |f t x| ≤ B :=
    fun t ht ht₁ => (step t ht ht₁).implicit_density ht hf
  have drop : Averaging.Drop f (fun t x => δ * Real.log (S t x)) q
      (δ * Real.log 2 - 2 * B * q) := Averaging.drop w hb nn hd hq hq₁.le small
    (fun t _ _ => b.smooth_ratio (w t)) bound pos (fun t ht ht₁ => (tests t ht ht₁).1)
    (fun t ht ht₁ x => ((tests t ht ht₁).2 x).2)
    (fun t ht ht₁ v hv hv₁ => (step t ht ht₁).cross (step v hv hv₁) hn ht hv)
  exact improve f S drop bound pos C hc (fun t ht ht₁ x => ((tests t ht ht₁).2 x).1)

omit [CompactSpace X] in
/-- A family through any prescribed solution, with arbitrary values
outside (0,1]. No uniqueness in the space of chart extensions is needed. -/
private theorem through {g : b.SameClass} (solve : ImplicitSolvableAt g) {s : ℝ}
    {v : a.Potential} (hv : v.Represents g.val (fun x => -s * b.ratio v x)) :
    ∃ w : ℝ → a.Potential, w s = v ∧
      ∀ t, 0 < t → t ≤ 1 → (w t).Represents g.val (fun x => -t * b.ratio (w t) x) := by
  have ex (t : ℝ) : ∃ z : a.Potential, (t = s → z = v) ∧
      (0 < t → t ≤ 1 → z.Represents g.val (fun x => -t * b.ratio z x)) := by
    by_cases h : t = s
    · subst t
      exact ⟨v,fun _ => rfl,fun _ _ => hv⟩
    by_cases ht : 0 < t ∧ t ≤ 1
    · obtain ⟨z,hz⟩ := solve t ht.1 ht.2
      exact ⟨z,fun e => (h e).elim,fun _ _ => hz⟩
    exact ⟨v,fun _ => rfl,fun a b => (ht ⟨a,b⟩).elim⟩
  choose w hw using ex
  exact ⟨w,(hw s).1 rfl,fun t => (hw t).2⟩

theorem lowerMetric (hn : 0 < Fintype.card ι)
    (osc : PotentialOscillation b) : LowerMetric b := by
  intro B hb
  obtain ⟨η,D,hη,hη₁,hd,bound⟩ := trace_power hn osc B hb
  refine ⟨η,D⁻¹,hη,hη₁,inv_pos.mpr hd,?_⟩
  intro g solve hf t ht ht₁ v hv
  obtain ⟨w,rfl,step⟩ := through solve hv
  apply b.trace_domination _ (by positivity)
  intro x
  rw [Real.rpow_sub ht, Real.rpow_one]
  have h := bound g hf w step t ht ht₁ x
  have p := Real.rpow_pos_of_pos ht η
  field_simp
  linarith only [h]

end PCF.LCMA
