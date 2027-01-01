module

public import Kahler.LogSubmean
import Kahler.PeakMeanLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mean-value estimate for the actual extremal density

Remove both the pole normalization and the probability normalization
before testing a regularization. This keeps the constant independent
of the value of the potential at the pole and of the extremal mass.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {μ : Measure X} {i : κ}
  {Ω : Set (ι → ℂ)} {s : Set X} {h : X → ℂ} {q y : X} {j : ℕ} {c C M b : ℝ}

theorem LogSubmean.extremal
    (mean : k.LogSubmean μ (a.e i '' Ω) s y (2^j*c) C M)
    (src : Ω ⊆ (a.e i).source) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hb : 0 < b) (hi : b ≤ 1/2)
    (min : WeightedMinimum μ (fun x => c * k.v i ((a.e i).symm x)) q
      (a.holomorphicClass i Ω) j b h) :
    let w := extremalDensity μ (fun x => c * k.v i ((a.e i).symm x)) q j b h
    C * w y ≤ M * ∫ x in s, w x ∂μ := by
  let φ x := c * k.v i ((a.e i).symm x)
  let V x := 2^j*c * k.v i ((a.e i).symm x)
  let W := peakWeight h V (b/2) 0
  let A := Real.exp (2^j * φ q) / extremalMass μ φ q j b h
  have pa : 0 < A := div_pos (Real.exp_pos _) min.pos
  have eq : extremalDensity μ φ q j b h = fun x => A * W x := by
    funext x
    dsimp only [A,W,extremalDensity,scaledWeight,peakWeight]
    rw [mul_sub, neg_sub, Real.exp_sub,Real.exp_neg]
    unfold φ V
    rw [mul_assoc (2^j)]
    ring
  have int : Integrable W μ := by
    have norm := min.normalized.2.1
    change Integrable (extremalDensity μ φ q j b h) μ at norm
    rw [eq] at norm
    simpa only [← mul_assoc,inv_mul_cancel₀ pa.ne',one_mul] using norm.const_mul A⁻¹
  have pos := half_pos hb
  have bound : C * W y ≤ M * ∫ x in s, W x ∂μ :=
    peak_mean_limit (h := h) (V := V) pos (by linarith) hc hm int.integrableOn
      (fun _ he => mean.regularized src min.mem pos.le he)
  change C * extremalDensity μ φ q j b h y ≤ M * ∫ x in s, extremalDensity μ φ q j b h x ∂μ
  rw [eq,integral_const_mul,mul_left_comm C,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left bound pa.le

end Kahler.ComplexCover.Potential
