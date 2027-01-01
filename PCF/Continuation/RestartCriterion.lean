module

public import PCF.Continuation.W1pToC2Alpha
import Mathlib.Tactic.Linarith

/-!
# Finite continuation by restarting before T

This quantitative variant of Cheng–Tian Corollary 4.7 assumes uniform
short-time existence on bounded data. It never evaluates the old path at T.
The regularity and the local Cauchy assumptions are independent.
-/

@[expose] public section
namespace PCF.ContinuationEstimates
open Set Filter
open scoped Topology

variable {H X : Type*} {d : Equation H X} {a : Norms H d.n}

def Extends (d : Equation H X) (φ : ℝ → H) (T : ℝ) : Prop :=
  ∃ U : ℝ, T < U ∧ ∃ ψ, d.solution ψ (Ico 0 U) ∧ EqOn ψ φ (Ico 0 T)

/-- Only a local theorem, with τ independent of the state within the bounds. -/
def UniformStart (d : Equation H X) (a : Norms H d.n) : Prop :=
  ∀ B A : ℝ, ∃ τ : ℝ, 0 < τ ∧ ∀ h : H, (∀ x, |d.F h x| ≤ B) →
    a.potential a.α h ≤ A → ∃ ψ, ψ 0 = h ∧ d.solution ψ (Ico 0 τ)

/-- Locality, invariance under translating time and initial uniqueness. -/
structure Cauchy (d : Equation H X) : Prop where
  locality : ∀ φ I, (∀ t ∈ I, ∃ ψ J, d.solution ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
    d.solution φ I
  translate : ∀ φ s T c, d.solution φ (Ico s T) →
    d.solution (fun t => φ (t+c)) (Ico (s-c) (T-c))
  overlap : External.Uniqueness d

/-- Glue at an interior overlap. Near T we use the second branch on both
sides, so the seam is not a new regularity assumption. -/
theorem Cauchy.paste (c : Cauchy d) {φ ψ : ℝ → H} {s T U : ℝ}
    (hst : s < T) (htu : T < U)
    (old : d.solution φ (Ico 0 T)) (fresh : d.solution ψ (Ico s U))
    (same : EqOn φ ψ (Ico s T)) : Extends d φ T := by
  let ζ := fun t => if t < T then φ t else ψ t
  have he : EqOn ζ φ (Ico 0 T) := fun t ht => ite_eq_left ht.2
  have he' : EqOn ζ ψ (Ico s U) := by
    intro t ht
    by_cases h : t < T
    · exact (ite_eq_left h).trans (same ⟨ht.1, h⟩)
    · exact ite_eq_right h
  refine ⟨U, htu, ζ, c.locality ζ _ ?_, he⟩
  intro t ht
  by_cases h : t < T
  · refine ⟨φ, _, old, ?_, he⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T, Iio_mem_nhds h, fun _ hu => ⟨hu.2.1, hu.1⟩⟩
  · refine ⟨ψ, _, fresh, ?_, he'⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ici s, Ici_mem_nhds (hst.trans_le (le_of_not_gt h)), fun _ hu => ⟨hu.1, hu.2.2⟩⟩

/-- Bounded data on any final subinterval suffice for extension. -/
theorem extend_of_tail (c : Cauchy d) (start : UniformStart d a)
    {φ : ℝ → H} {T r B A : ℝ} (sol : d.solution φ (Ico 0 T))
    (hr : 0 ≤ r) (hrt : r < T)
    (hf : ∀ t ∈ Ico r T, ∀ x, |d.F (φ t) x| ≤ B)
    (ha : ∀ t ∈ Ico r T, a.potential a.α (φ t) ≤ A) :
    Extends d φ T := by
  obtain ⟨τ, hp, hτ⟩ := start B A
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt hrt (sub_lt_self T hp))
  obtain ⟨hrs, hts⟩ := max_lt_iff.mp hs
  have hs₀ := hr.trans hrs.le
  have htu : T < s + τ := sub_lt_iff_lt_add.mp hts
  have tr : d.solution φ (Ico s T) := c.locality φ _ (fun _ _ =>
    ⟨φ, _, sol, mem_of_superset self_mem_nhdsWithin
      (fun _ h => ⟨hs₀.trans h.1, h.2⟩), fun _ _ => rfl⟩)
  have old := c.translate φ s T s tr
  rw [sub_self] at old
  obtain ⟨ψ, hi, fresh⟩ := hτ _ (hf s ⟨hrs.le, hst⟩) (ha s ⟨hrs.le, hst⟩)
  have eq := c.overlap _ _ _ _ old fresh (by simpa using hi.symm)
  have fresh' := c.translate ψ 0 τ (-s) fresh
  rw [zero_sub, neg_neg, sub_neg_eq_add, add_comm τ] at fresh'
  apply c.paste hst htu sol fresh'
  intro t ht
  have ho : t - s ∈ Ico 0 (T-s) ∩ Ico 0 τ :=
    ⟨⟨sub_nonneg.mpr ht.1, sub_lt_sub_right ht.2 _⟩,
      ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2, htu]⟩⟩
  simpa only [sub_eq_add_neg, add_assoc,
    neg_add_cancel, add_zero] using eq ho

variable [PseudoMetricSpace X]

/-- The fixed-tolerance continuation criterion. Pressure need only be
approximable at the one tolerance chosen from the bound on F. -/
theorem criterion (r : Analysis d a) (c : Cauchy d) (start : UniformStart d a)
    (B : ℝ) (hb : 0 ≤ B) : ∃ δ : ℝ, 0 < δ ∧ ∀ w, Modulus w →
    ∀ φ T, 0 < T → d.solution φ (Ico 0 T) →
      (∀ t ∈ Ico 0 T, ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico 0 T, Near w δ (d.P (φ t))) → Extends d φ T := by
  obtain ⟨δ, hp, h⟩ := r.interior B hb
  refine ⟨δ, hp, ?_⟩
  intro w hw φ T ht sol hf near
  obtain ⟨A, hA⟩ := h w hw T (T/2) ht (half_pos ht)
  specialize hA φ _ sol 0
  simp only [zero_add] at hA
  exact extend_of_tail c start sol (half_pos ht).le (half_lt_self ht)
    (fun t hmem => hf t ⟨(half_pos ht).le.trans hmem.1, hmem.2⟩)
    (hA Subset.rfl hf near)

end PCF.ContinuationEstimates
