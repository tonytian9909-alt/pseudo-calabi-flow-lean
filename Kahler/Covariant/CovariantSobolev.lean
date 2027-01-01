module

public import Kahler.Covariant.PointwiseCovariant
public import Kahler.RiemannianAverage
public import Kahler.Sobolev.Sobolev
import Kahler.ProductGeometry.ProductVolume
public import Kahler.Covariant.FirstCovariant

/-! # Scalar Sobolev norms in the background Riemannian metric

The norm convention is the sum of the individual Lᵠ norms, using the
full Riemannian volume. The local density below sums the unrooted powers.
Only smooth functions on compact manifolds are used in the comparisons.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {φ : X → ℝ}
  {q L : ℝ} {k : ℕ}

def jetDensity (b : a.Potential) (k : ℕ) (q : ℝ) (φ : X → ℝ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range (k+1), b.scalarJetNorm φ j x ^ q

theorem jetDensity_nonneg (b : a.Potential) (k : ℕ) (q : ℝ) (φ : X → ℝ) (x : X) :
    0 ≤ b.jetDensity k q φ x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (b.scalarJetNorm_nonneg _ _ _) _

theorem continuous_jetDensity (hb : b.Smooth) (sf : a.SmoothScalar φ) (k : ℕ) (hq : 0 ≤ q) :
    Continuous (b.jetDensity k q φ) :=
  continuous_finsetSum _ fun j _ =>
    (continuous_scalarJetNorm hb sf j).rpow_const fun _ => .inr hq

theorem scalarJetNorm_le_density (b : a.Potential) (φ : X → ℝ) (x : X)
    (hq : 0 < q) {j : ℕ} (hj : j ≤ k) :
    b.scalarJetNorm φ j x ≤ b.jetDensity k q φ x ^ q⁻¹ :=
  (Real.le_rpow_inv_iff_of_pos (b.scalarJetNorm_nonneg _ _ _)
    (b.jetDensity_nonneg _ _ _ _) hq).mpr (Finset.single_le_sum (f := fun l =>
      b.scalarJetNorm φ l x ^ q) (fun _ _ => Real.rpow_nonneg (b.scalarJetNorm_nonneg _ _ _) _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]

def covariantSobolev (b : a.Potential) (k : ℕ) (q : ℝ) (φ : X → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), moment b.riemannianVolume q (b.scalarJetNorm φ j) ^ q⁻¹

/-- At order one this convention is exactly the one used for the
right hand side of the complex Monge–Ampère equation. -/
theorem covariantSobolev_one (hb : b.Smooth) (sf : a.SmoothScalar φ) (q : ℝ) :
    b.covariantSobolev 1 q φ = sobolev b.riemannianVolume q φ (b.differentialNorm φ) := by
  have z : b.scalarJetNorm φ 0 = fun x => |φ x| := funext (b.scalarJetNorm_zero φ)
  have d : b.scalarJetNorm φ 1 = b.differentialNorm φ := funext (scalarJetNorm_one hb sf)
  simp [covariantSobolev, Finset.sum_range_succ, z, d, sobolev]

theorem covariantSobolev_nonneg (b : a.Potential) (k : ℕ) (q : ℝ) (φ : X → ℝ) :
    0 ≤ b.covariantSobolev k q φ := Finset.sum_nonneg fun _ _ =>
  Real.rpow_nonneg (moment_nonneg _ _ (b.scalarJetNorm_nonneg _ _)) _

theorem moment_scalarJetNorm_le (hq : 0 < q) (hL : 0 ≤ L)
    (cap : b.covariantSobolev k q φ ≤ L) {j : ℕ} (hj : j ≤ k) :
    moment b.riemannianVolume q (b.scalarJetNorm φ j) ≤ L ^ q :=
  (Real.rpow_inv_le_iff_of_pos (moment_nonneg _ _ (b.scalarJetNorm_nonneg _ _)) hL hq).mp
    ((Finset.single_le_sum (f := fun l =>
      moment b.riemannianVolume q (b.scalarJetNorm φ l) ^ q⁻¹) (fun _ _ =>
        Real.rpow_nonneg (moment_nonneg _ _ (b.scalarJetNorm_nonneg _ _)) _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans cap)

variable [CompactSpace X]

theorem integral_jetDensity_le (hb : b.Smooth) (sf : a.SmoothScalar φ)
    (hq : 0 < q) (hL : 0 ≤ L) (cap : b.covariantSobolev k q φ ≤ L) :
    (∫ x, b.jetDensity k q φ x ∂b.riemannianVolume) ≤ ((k+1 : ℕ) : ℝ) * L ^ q := by
  let := b.riemannianVolume_finite
  unfold jetDensity
  rw [integral_finsetSum]
  · refine (Finset.sum_le_sum fun j hj =>
      moment_scalarJetNorm_le hq hL cap (j := j) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  · exact fun j _ => integrable_pow (continuous_scalarJetNorm hb sf j) hq.le

end Kahler.ComplexCover.Potential
