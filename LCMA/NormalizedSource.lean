module

public import LCMA.LpEstimates
public import Kahler.PowerNormalization

/-! # Tian–Zheng Remark 5.11

The only property of the normalized density used in this step is
a continuous auxiliary solution with controlled oscillation. This
implication does not presuppose higher integrability of the residual.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν
local notation "J" => ContinuousMap.toLp 2 μ ℝ

variable {s : ModulusConstants} {Λ K O : ℝ} {u f r : X → ℝ}

/-- The nonzero Lⁿ case. The estimate and the modulus refer to the
same representative. O controls the sup norm independently of ψ. -/
theorem MixedEstimates.normalized_source (e : MixedEstimates w ν g s Λ)
    (h : ChartSolution ν g u f) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → Dinew b)
    (hk : 0 ≤ K) (mem : MemLp r n μ) (pos : 0 < lpNorm r n μ)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|)
    {ψ : C(X, ℝ)} (power : UnitPower b ψ (weightMeasure μ (normalizedPower μ n r)))
    (osc : ∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + O) :
    let B := lpNorm r n μ
    let D := Λ ^ (n:ℝ)⁻¹ / n * B
    ∃ v : C(X, ℝ), ⇑v =ᵐ[μ] u ∧ ‖v‖ ≤ s.lpConstant n Λ O * (K + B) ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → continuousModulus v d ≤ (2 + s.D) *
        ((K+D) * (s.T * d ^ (s.α * s.η)) +
          D * (s.C * continuousModulus ψ (d ^ (s.α * s.η / 2)))) := by
  intro B D
  obtain ⟨_,_,_,eq⟩ := normalizedPower_spec hn mem pos
  have src := MixedSource.of_power w ν hb hn hg rho high (A := 0) le_rfl hk pos.le
    mem.aestronglyMeasurable.aemeasurable (f := f) (by simpa only [zero_add] using size) power eq.le
  obtain ⟨v,hv,mod⟩ := e.modulus h src
  refine ⟨v,hv,?_,fun d hd le => by simpa only [mul_zero,zero_mul,zero_add] using mod d hd le⟩
  obtain ⟨l,ran⟩ := osc
  have ae : ∀ᵐ x ∂μ, l ≤ J ψ x ∧ J ψ x ≤ l + O := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ψ] with x hx
    rw [hx]
    exact ran x
  have bound := e.truncated h src ae one_pos le_rfl
  rw [zero_mul,mul_zero,zero_add,Real.one_rpow,mul_one] at bound
  let L := max s.T (s.residual n Λ O)
  have lt : s.T ≤ L := le_max_left _ _
  have c : Λ ^ (n:ℝ)⁻¹ / n * (s.T + O) ≤ L :=
    (le_add_of_nonneg_left e.density_pos.le).trans (le_max_right _ _)
  rw [ModulusConstants.lpConstant,mul_assoc]
  apply (e.solution h).norm_le_at_one hv
    (mul_nonneg (s.trace_nn.trans lt) (add_nonneg hk pos.le))
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_add L,mul_comm K,mul_right_comm _ (lpNorm r n μ)]
  exact add_le_add (mul_le_mul_of_nonneg_right lt hk) (mul_le_mul_of_nonneg_right c pos.le)

end LCMA
