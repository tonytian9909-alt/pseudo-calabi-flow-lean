module

public import Kahler.CoverResolvent
import Kahler.CoverShift
import Mathlib.Tactic.Linarith

/-! # From a density estimate to interior oscillation decay

In the bounded source case of Tian–Zheng, Proposition 4.8, the constant
rK compensates the source directly. For a pair of points one can use
two translates of ±v anchored at the points instead of taking extrema
on the outer domain.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X}

/-- The classical tests needed from the local density theorem, Lemma 4.4. -/
def DensityToPoint (g : a.Potential) (μ : Measure X) (ρ : X → ℝ)
    (D B I : Set X) (r c : ℝ) : Prop :=
  ∀ w, a.Twice w → (∀ x ∈ D, 0 < w x) →
    (∀ x ∈ D, r * (ρ x * g.laplacian w x) ≤ w x) →
    μ.real B ≤ 2 * μ.real (B ∩ {x | (1 : ℝ) / 2 ≤ w x}) →
    ∀ x ∈ I, c ≤ w x

namespace DensityToPoint
variable {g : a.Potential} {μ : Measure X} [IsFiniteMeasure μ] {ρ : X → ℝ}
  {D B I : Set X} {r c K O : ℝ}

omit [TopologicalSpace X] in
private theorem half_cover {h k : X → ℝ} (sub : B ⊆ D)
    (cover : ∀ x ∈ D, O ≤ h x + k x) :
    μ.real B ≤ 2 * μ.real (B ∩ {x | O / 2 ≤ h x}) ∨
      μ.real B ≤ 2 * μ.real (B ∩ {x | O / 2 ≤ k x}) := by
  have split : B ⊆ (B ∩ {x | O / 2 ≤ h x}) ∪ (B ∩ {x | O / 2 ≤ k x}) := by
    intro x hx
    rcases le_or_gt (O / 2) (h x) with he | he
    · exact Or.inl ⟨hx,he⟩
    · exact Or.inr ⟨hx,show O / 2 ≤ k x by linarith only [cover x (sub hx), he]⟩
  have mass := (measureReal_mono (μ := μ) split).trans (measureReal_union_le _ _)
  by_contra! lt
  linarith only [mass, lt.1, lt.2]

/-- For a nonnegative test h, add a constant strictly larger than rK
and divide by O. Quantifying over every such shift removes the slack. -/
theorem lower (gain : g.DensityToPoint μ ρ D B I r c) (hr : 0 < r)
    (hk : 0 ≤ K) (ho : 0 < O) {h : X → ℝ} (hh : a.Twice h)
    (nonneg : ∀ y ∈ D, 0 ≤ h y) (upper : ∀ y ∈ D, ρ y * g.laplacian h y ≤ K)
    (mass : μ.real B ≤ 2 * μ.real (B ∩ {y | O / 2 ≤ h y})) :
    ∀ x ∈ I, c * O ≤ h x + r * K := by
  intro x hx
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  let s := h x - d
  have shift : r * K < -s := by unfold s; linarith only [hd]
  have pos := (mul_nonneg hr.le hk).trans_lt shift
  let w (y) := O⁻¹ * (h y - s)
  have reg : a.Twice (fun y => h y - s) := fun i => (hh i).sub contDiffOn_const
  have hw : a.Twice w := fun i => contDiffOn_const.mul (reg i)
  have lap (y : X) : g.laplacian w y = O⁻¹ * g.laplacian h y := by
    simpa only [zero_mul, add_zero, g.laplacian_sub_const] using!
      g.laplacian_linear reg hh O⁻¹ 0 y
  have test : c ≤ w x := by
    refine gain w hw (fun y hy => mul_pos (inv_pos.mpr ho) ?_) ?_ ?_ x hx
    · linarith only [nonneg y hy, pos]
    · intro y hy
      rw [lap, mul_left_comm (ρ y), mul_left_comm r]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ho).le
      linarith only [nonneg y hy, shift, mul_le_mul_of_nonneg_left (upper y hy) hr.le]
    · refine mass.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) zero_le_two)
      rintro y ⟨hy, hlevel⟩
      refine ⟨hy, (le_inv_mul_iff₀ ho).mpr ?_⟩
      change O / 2 ≤ h y at hlevel
      linarith only [pos, hlevel]
  have e := (le_inv_mul_iff₀ ho).mp test
  unfold s at e
  linarith only [e]

/-- The ordered difference v(y) − v(x) is controlled by testing either
v − v(y) + O at x or v(x) + O − v at y. Both values agree. -/
theorem oscillation (gain : g.DensityToPoint μ ρ D B I r c) (hr : 0 < r)
    (subB : B ⊆ D) (subI : I ⊆ D) {v : X → ℝ} {K O : ℝ}
    (hv : a.Twice v) (hk : 0 ≤ K) (rhs : ∀ x, |ρ x * g.laplacian v x| ≤ K)
    (osc : ∀ x ∈ D, ∀ y ∈ D, |v x - v y| ≤ O) :
    ∀ x ∈ I, ∀ y ∈ I, |v x - v y| ≤ (1 - c) * O + r * K := by
  suffices diff : ∀ x ∈ I, ∀ y ∈ I, v y - v x ≤ (1 - c) * O + r * K by
    intro x hx y hy
    exact abs_sub_le_iff.mpr ⟨diff y hy x hx, diff x hx y hy⟩
  intro x hx y hy
  have xy := (abs_le.mp (osc y (subI hy) x (subI hx))).2
  rcases (abs_nonneg _).trans (osc x (subI hx) y (subI hy)) |>.eq_or_lt with h | ho
  · rw [← h, mul_zero, zero_add]
    exact (xy.trans_eq h.symm).trans (mul_nonneg hr.le hk)
  let left (z) := v z - (v y - O)
  let right (z) := -v z - (-(v x + O))
  have cover : ∀ z ∈ D, O ≤ left z + right z := by
    intro z _
    unfold left right
    linarith only [xy]
  rcases half_cover (μ := μ) subB cover with mass | mass
  · have hl : a.Twice left := fun i => (hv i).sub contDiffOn_const
    have h := gain.lower hr hk ho hl (fun z hz => by
      unfold left
      linarith only [(abs_le.mp (osc y (subI hy) z hz)).2]) (fun z _ => by
        rw [show g.laplacian left = g.laplacian v from g.laplacian_sub_const _ v]
        exact (abs_le.mp (rhs z)).2) mass x hx
    unfold left at h
    linarith only [h]
  · have hu : a.Twice right := fun i => (hv i).neg.sub contDiffOn_const
    have h := gain.lower hr hk ho hu (fun z hz => by
      unfold right
      linarith only [(abs_le.mp (osc z hz x (subI hx))).2]) (fun z _ => by
        have e : g.laplacian (fun y => -v y) z = -g.laplacian v z := by
          simpa only [neg_one_mul, zero_mul, add_zero] using! g.laplacian_linear hv hv (-1) 0 z
        unfold right
        rw [g.laplacian_sub_const, e, mul_neg]
        exact neg_le.mpr (abs_le.mp (rhs z)).1) mass y hy
    unfold right at h
    linarith only [h]

end DensityToPoint
end Kahler.ComplexCover.Potential
