module

public import LCMA.DiscreteShift
public import LCMA.ProjectedVolumes
public import LCMA.LogBandEstimate
public import LCMA.LogSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic continuity from the projected volume average

Tian–Zheng (5.44) and Claim 5.22 in dimension n ≥ 2. The dyadic
absorption fixes the power k independently of the band. The source
bound pays for k rⱼ and the Lⁿ bound pays for the other J pieces.
The geometric input (5.22) is used only for J = ⌈3b/|log α|⌉.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory LogBands LogBandEstimate
open scoped ENNReal

/-- Pass from projected capacities at each pole to the single
geometric hypothesis of the discrete shift. -/
theorem VolumeAverage.of_chains {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {D : ℝ → X → X → ℝ} {r : ℕ → ℝ} {n J : ℕ} {C L : ℝ}
    (hn : 2 ≤ n) (hc : 0 < C) (hr : ∀ i, 0 < r i)
    (hv : ∀ z i, 0 < blockVolumes μ D r z i)
    (chains : ∀ z, ∃ (MA : (Y → ℝ) → Measure Y) (h : ℕ → Y → ℝ) (E c : ℕ → ℝ),
      ProjectedVolumes.Chain MA n r (blockVolumes μ D r z) C J h E c ∧
      InverseCapacity.radius (n-1) (E J) ≤ L * J) :
    VolumeAverage μ D r n (ProjectedVolumes.factor n C * L) J := by
  intro z
  obtain ⟨_,_,_,_,chain,last⟩ := chains z
  exact chain.average hn hc (fun i _ => hr i) (fun i _ => hv z i) last

namespace LogBandEstimate

/-- The top scale is lost only in the late term. The first term
has coefficient k because the small-scale mass is k rⱼ. -/
def discreteConstant (n k : ℕ) (a r D : ℝ) : ℝ :=
  max k (D * (1 + 3 / |Real.log a|) ^ (((n:ℝ)-1)/n) / r)

theorem discrete {n k : ℕ} {a r D N K m b : ℝ} (hn : 1 < n)
    (ha : 0 < a) (ha₁ : a < 1) (hr : 0 < r) (hb : 1 ≤ b) (hd : 0 ≤ D)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (norm : N ≤ K ^ (n:ℝ)⁻¹ * b ^ (-m / n)) :
    ((k:ℝ) * (a ^ steps a b * r) * Real.exp (2*b) +
      D * N * (steps a b : ℝ)^(((n:ℝ)-1)/n)) / r ≤
      discreteConstant n k a r D *
        (Real.exp (-b) + K ^ (n:ℝ)⁻¹ * b ^ (-((m - (n:ℝ) + 1) / n))) := by
  rw [add_div, mul_add (discreteConstant _ _ _ _ _)]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [div_le_iff₀ hr]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (step_radius_le ha ha₁ hr b) (Nat.cast_nonneg k))
      (Real.exp_pos _).le).trans_eq ?_
    rw [cutoff,mul_assoc _ (r * _),mul_assoc r,← Real.exp_add,
      show -3 * b + 2 * b = -b by ring]
    ring
  · exact (div_le_div_of_nonneg_right (moment_steps hn hb hd hN norm a) hr.le).trans
      ((div_mul_eq_mul_div _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (mul_nonneg (Real.rpow_nonneg hK _)
          (Real.rpow_nonneg (one_pos.trans_le hb).le _))))

end LogBandEstimate

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {p : H → b.SameClass}
  {d : Family H X} {B : ℝ} {δ : H → ℝ → X → X → ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν
local notation "n" => Fintype.card ι

/-- Uniform version of Claim 5.22 for the actual shifted bands.
The time threshold comes before the scale ratio and the volume bound.
The constant is fixed before the metric, the Poisson realization,
the logarithmic moment order and the source. -/
theorem SpatialControl.log_bands (c : SpatialControl d p μ B δ)
    (density : ∀ h, b.ratio (p h).val = d.F h) (hn : 2 ≤ n) :
    ∃ S : ℝ, 0 < S ∧ S ≤ 1 ∧
    ∀ α r L : ℝ, 0 < α → α < 1 → 0 < r → r ≤ S → 0 ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∀ h, (∀ x, |d.F h x| ≤ B) →
      (∀ J : ℕ, 1 ≤ J → VolumeAverage μ (δ h) (fun i => α^i*r) n L J) →
      ∀ {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      SlicePoisson (p h) E Y →
      ∀ {s : ModulusConstants} (est : WeakEstimates w ν (p h) s),
      ∀ {f : X → ℝ} (hf : AEMeasurable f μ) {m K : ℝ}, 0 ≤ m → 0 ≤ K →
        Integrable (fun x => |f x| ^ n * height f x ^ m) μ →
        (∫ x, |f x| ^ n * height f x ^ m ∂μ) ≤ K →
        ∀ t, ∀ ht : 0 < t, t ≤ 1 → ∀ l : ℝ, 1 ≤ l →
          eLpNorm (⇑(est.bandSolution hf ht l)) ∞ μ ≤ ENNReal.ofReal
            (C * (Real.exp (-l) + K ^ (n:ℝ)⁻¹ * l ^ (-LogModulus.exponent n m))) := by
  obtain ⟨k,S,A,hk,hs,hi,ha,shift⟩ := c.discrete_shift w ν density
  refine ⟨S,hs,hi,?_⟩
  intro α r L hp hα hr rs hl
  let D := ResolventBlocks.lateConstant n k α A L
  have hd : 0 ≤ D := ResolventBlocks.lateConstant_nonneg hn hk hp hα ha hl
  refine ⟨discreteConstant n k α r D,(Nat.cast_pos.mpr hk).trans_le (le_max_left _ _),?_⟩
  intro h hb avg E Y _ _ _ _ _ _ P s est f hf m K hm hK int moment t ht ht₁ l hl₁
  let R (i : ℕ) := α^i*r
  have zero : R 0 = r := by simp [R]
  have step (i : ℕ) : R (i+1) = α * R i := by unfold R; rw [pow_succ',mul_assoc]
  let hu := band_memLp hf l 2
  have sol := (est.unique t ht (hu.toLp (band f l))).choose_spec.1
  have apply := shift h hb P hn hp hα (fun i => show 0 < R i by unfold R; positivity)
    (zero.trans_le rs) step hl (avg _ (one_le_steps hp hα hl₁)) hu
    (band_memLp hf l n) (band_nonneg f l) (band_le_exp f l) ht ht₁ sol
  rw [zero] at apply
  have norm := LogBands.lpNorm_le hf (by omega : 0 < n) hm (one_pos.trans_le hl₁) int moment
  rw [LogModulus.exponent,ite_eq_right (by omega : n ≠ 1)]
  exact apply.trans (ENNReal.ofReal_le_ofReal
    (discrete (k := k) hn hp hα hr hl₁ hd hK lpNorm_nonneg norm))

end LCMA
