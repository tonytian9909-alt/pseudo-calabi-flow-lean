module

public import LCMA.SquarePeriods
public import LCMA.ConeWeak
public import LCMA.ConePSH

/-! # Strictness in every dimension at least two

On the universal cover add the Euclidean potential before testing
plurisubharmonicity. The distributional formula permits tests depending
on all coordinates. The positive mixed density is n+f.
-/
@[expose] public section
noncomputable section
namespace LCMA.MixedStrictness
open Kahler MeasureTheory SquarePeriods SmallQuotientBall Set
open scoped ENNReal ContDiff

local instance curveMeasurable : MeasurableSpace Curve := borel Curve
local instance curveBorel : BorelSpace Curve := ⟨rfl⟩

abbrev Factors (n : ℕ) := Fin (n-1) → Curve

def probability (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [CompactSpace E] : Measure E := Measure.addHaarMeasure ⊤

instance haar (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [CompactSpace E] : (probability E).IsAddHaarMeasure := by
  unfold probability
  infer_instance

instance mass (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [CompactSpace E] : IsProbabilityMeasure (probability E) :=
  ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

local notation "q" => QuotientAddGroup.mk' lattice

/-- Section 5.3.5 with a Lipschitz potential, a centered solution and a
failure of (1.9) for every bounded summand and every finite top power. -/
theorem square_example (n : ℕ) (hn : 2 ≤ n) :
    let i : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    let μ := probability Curve
    let τ := probability (Factors n)
    let ρ := μ.prod τ
    let f : Curve × Factors n → ℝ := productForcing
    let u := normalizedCone μ τ
    (∀ x : Curve, ContinuousPSHOn univ
      (fun z : Fin n → ℂ => (∑ j, ‖z j‖^2 / 2) + cone (x + q (z i)))) ∧
    (∀ x y, |u x - u y| ≤ 2 * dist x y) ∧ (∫ z, u z ∂ρ) = 0 ∧
    Integrable f ρ ∧ (∫ z, f z ∂ρ) = 0 ∧ ¬ MemLp f (n : ℝ≥0∞) ρ ∧
    (∀ z, 0 ≤ (n : ℝ) + f z ∧ |f z| ≤ n + (n + f z)) ∧
    (∀ y : Factors n, ∀ v : ℂ, MemLp (directional (fun z => u (z,y)) v) 2 μ ∧
      ∀ ξ : Curve → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
        (∫ x, u (x,y) * directional ξ v x ∂μ) =
          -∫ x, directional (fun z => u (z,y)) v x * ξ x ∂μ) ∧
    (∀ ξ : Curve × Factors n → ℝ, Continuous ξ →
      (∀ y, ContDiff ℝ 1 (fun z : ℂ => ξ (q z,y))) →
      (∫ z, ξ z * f z ∂ρ) = -(pairing μ τ ξ) / 2 ∧
      (∫ z, ξ z * |(n : ℝ) + f z| ∂ρ) =
        (∫ z, ξ z * n ∂ρ) - pairing μ τ ξ / 2 ∧
      ∀ b : OrthonormalBasis (Fin 2) ℝ ℂ, pairing μ τ ξ = ∫ y, ∫ x, ∑ j,
        directional (fun z => u (z,y)) (b j) x *
          directional (fun z => ξ (z,y)) (b j) x ∂μ ∂τ) ∧
    ∀ (A K B : ℝ) (r : Curve × Factors n → ℝ) (m : Measure (Curve × Factors n)),
      IsFiniteMeasure m → AEMeasurable r ρ →
      weightMeasure ρ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B^n) • m →
      ¬ ∀ᵐ x ∂ρ, |f x| ≤ A + K * n + |r x| := by
  intro i μ τ ρ f u
  have ht : τ ≠ 0 := NeZero.ne τ
  let c := ∫ z, productCone z ∂ρ
  exact ⟨fun x => cone_product_psh_at chart x i,normalized_lipschitz μ τ,normalized_centered μ τ,
    product_integrable chart,product_centered chart,product_not_memLp chart ht hn,
    fun z => forcing_mixed hn z.1,fun _ v => cone_weak chart c v,fun _ ct sm =>
      ⟨product_equation chart ct sm,product_mixed chart hn ct sm,fun b => pairing_eq chart b c sm⟩,
    fun A K B _ _ _ hr cap => no_power_decomposition chart ht hn A K B hr cap⟩

end LCMA.MixedStrictness
