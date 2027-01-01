module

public import Kahler.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kahler.CoverShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The shifted trace barrier in Tian–Zheng, Claim 4.7

The auxiliary metric enters only through its trace S, the potential
identity and the lower comparison with T. Comparison is applied to
the given classical solution, without assuming a positive inverse.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA.TraceBarrier
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (u : a.Potential)

private theorem lap_mul {f : X → ℝ} (hf : a.Twice f) (d : ℝ) (x : X) :
    u.laplacian (fun y => d * f y) x = d * u.laplacian f x := by
  simpa only [zero_mul, add_zero] using u.laplacian_linear hf hf d 0 x

/-- The expression t(A − f) written with a constant shift of f. -/
def barrier (t A : ℝ) (f : X → ℝ) (x : X) := -t * (f x - A)

theorem shifted {f S : X → ℝ} {t : ℝ} (ht : 0 < t) (hf : a.Twice f)
    (lap : ∀ x, t * u.laplacian f x = S x - Fintype.card ι) (A : ℝ) (ρ : X → ℝ) (x : X) :
    t⁻¹ * barrier t A f x - ρ x * u.laplacian (barrier t A f) x =
      A - f x - Fintype.card ι * ρ x + ρ x * S x := by
  have ha : a.Twice (fun y => f y - A) := fun i => (hf i).sub contDiffOn_const
  unfold barrier
  rw [lap_mul u ha, u.laplacian_sub_const, neg_mul, mul_neg, inv_mul_cancel_left₀ ht.ne',
    neg_mul, lap]
  ring

private theorem gain {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (η D : ℝ) :
    c * t ^ (1 - η) * (D / c * t ^ η) = t * D := by
  calc
    _ = c * (D / c) * (t ^ (1 - η) * t ^ η) := by ring
    _ = _ := by
      rw [mul_div_cancel₀ _ hc.ne', ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one, mul_comm]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- Claim 4.7 with its explicit coefficient. Positivity of the time scale
is enough for this step. The range of η is left to the trace comparison. -/
theorem upper (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {ρ T S f z : X → ℝ} {t η c B Λ : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hρ : ∀ x, 0 < ρ x) (cap : ∀ x, ρ x ≤ Λ) (hf : a.Twice f)
    (hB : ∀ x, |f x| ≤ B) (lap : ∀ x, t * u.laplacian f x = S x - Fintype.card ι)
    (lower : ∀ x, c * t ^ (1 - η) * T x ≤ S x) (hz : a.Twice z)
    (eq : ∀ x, t⁻¹ * z x - ρ x * u.laplacian z x = ρ x * T x) :
    ∀ x, z x ≤ ((2 * B + Fintype.card ι * Λ + 1) / c) * t ^ η := by
  let A := B + Fintype.card ι * Λ + 1
  let k := c * t ^ (1 - η)
  have hk : 0 < k := mul_pos hc (Real.rpow_pos_of_pos ht _)
  have test : a.Twice (barrier t A f) :=
    fun i => contDiffOn_const.mul ((hf i).sub contDiffOn_const)
  have kz : a.Twice (fun x => k * z x) := fun i => contDiffOn_const.mul (hz i)
  have cmp : ∀ x, k * z x ≤ barrier t A f x := by
    apply Shifted.comparison (g := u) w ν (inv_pos.mpr ht) hρ kz test
    intro x
    rw [lap_mul u hz, shifted u ht hf lap]
    have margin : 1 ≤ A - f x - Fintype.card ι * ρ x := by
      unfold A
      linarith only [(abs_le.mp (hB x)).2,
        mul_le_mul_of_nonneg_left (cap x) (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
    have low : ρ x * (k * T x) ≤ ρ x * S x := mul_le_mul_of_nonneg_left (lower x) (hρ x).le
    linarith only [margin, low, congrArg (k * ·) (eq x)]
  intro x
  apply le_of_mul_le_mul_left _ hk
  refine (cmp x).trans ?_
  unfold k
  rw [gain hc ht]
  unfold barrier A
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hB x)).1 ht.le]

end PCF.LCMA.TraceBarrier
