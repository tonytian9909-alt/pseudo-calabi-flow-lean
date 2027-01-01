module

public import LCMA.SmoothEstimates
public import LCMA.LpEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform Lᵖ estimates, Tian–Zheng Corollary 1.8(iii)

The exponents α and η are those of Theorem 1.4. Choose them after
the two density bounds and before p. No constant depends on the
particular solution, K or the residual.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

namespace ModulusConstants

variable (s : ModulusConstants) {d p γ : ℝ}

/-- Intermediate integrability for an arbitrary subcritical exponent.
The strict upper endpoint is exactly the condition q > d. -/
theorem intermediate (hd : 0 < d) (hp : d < p) (hγ : 0 < γ)
    (lt : γ < s.α * (1 - d/p)) :
    let q := p * (1 - γ / s.α)
    d < q ∧ q < p ∧ s.α * (1 - q/p) = γ := by
  have ha := s.pos
  have pos := hd.trans hp
  have lo := (div_lt_iff₀' ha).mpr lt
  have hi := div_pos hγ ha
  dsimp only
  refine ⟨(div_lt_iff₀' pos).mp (by linarith only [lo]),?_,?_⟩
  · exact mul_lt_of_lt_one_right pos (sub_lt_self _ hi)
  · rw [mul_div_cancel_left₀ _ pos.ne',sub_sub_cancel,mul_div_cancel₀ _ ha.ne']

theorem midpoint (hd : 0 < d) (hp : d < p) :
    let q := (d + p) / 2
    d < q ∧ q < p ∧ s.α * (1 - q/p) = s.α/2 * (1 - d/p) := by
  have pos := hd.trans hp
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  field_simp
  ring

end ModulusConstants

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν

/-- Joint uniformity over the class for one choice of p and γ. -/
def UniformLpAt (b : a.Potential) (l Λ p γ β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g : b.SameClass, g.val.Smooth →
    (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      LpEstimates ν g p γ β C

/-- The estimates of Theorem 1.4 and Corollary 1.8(iii) with common
constants α,η. The midpoint choice costs no extra exponent parameter. -/
def UniformLpEstimates (b : a.Potential) : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ → ∃ s : ModulusConstants,
    (∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
        MixedEstimates w ν g s Λ) ∧
    ∀ p : ℝ, (n:ℝ) < p →
      let αp := s.α/2 * (1 - (n:ℝ)/p)
      UniformLpAt ν b l Λ p αp (min αp (s.α * s.η)) ∧
      ∀ γ : ℝ, 0 < γ → γ < s.α * (1 - (n:ℝ)/p) →
        UniformLpAt ν b l Λ p γ (min γ (s.α * s.η))

variable {w ν} in
theorem UniformWeakEstimates.lp [ConnectedSpace X] (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (ref : b.Kolodziej) (high : n ≠ 1 → Dinew b) :
    UniformLpEstimates w ν b := by
  intro l Λ hl le
  obtain ⟨s,est⟩ := e l Λ hl le
  refine ⟨s,est,fun p hp => ?_⟩
  have atExponent (γ q : ℝ)
      (choice : (n:ℝ) < q ∧ q < p ∧ s.α * (1 - q/p) = γ) :
      UniformLpAt ν b l Λ p γ (min γ (s.α * s.η)) := by
    obtain ⟨hq,hqp,rfl⟩ := choice
    obtain ⟨O,hO,power⟩ := powerBound ν ref hb hn hq
    exact ⟨_,s.lpConstant_pos n (hl.trans_le le) hO,fun g hg rho =>
      (est g hg rho).lp hb hn hg (fun x => (rho x).2) high hq hqp power⟩
  have dim : (0:ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨atExponent _ _ (s.midpoint dim hp),fun _ hγ lt =>
    atExponent _ _ (s.intermediate dim hp hγ lt)⟩

end LCMA
