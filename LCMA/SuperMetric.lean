module

public import LCMA.SuperEstimates
public import LCMA.HolderSeminorm

/-! # Sharp constants for linearized super-potentials

The default distance on test potentials is still the background L¹ distance.
For a prescribed exponent we equip the same set locally with the dual
metric. Both seminorms are computed from actual two-point quotients, even
when their value is infinite. A finite optimum is an admissible constant.
-/

@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal NNReal

private theorem bestBound_eq_of_iff {P : ℝ → Prop} {A : ℝ≥0∞}
    (h : ∀ K : ℝ, 0 ≤ K → (A ≤ ENNReal.ofReal K ↔ P K)) :
    SuperTest.bestBound P = A := by
  unfold SuperTest.bestBound
  refine le_antisymm ?_ (le_iInf₂ fun K hk => (h K hk.1).mpr hk.2)
  by_cases ht : A = ∞
  · rw [ht]
    exact le_top
  have cap := (h A.toReal ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal ht).symm.le
  exact iInf_le_of_le A.toReal (iInf_le_of_le ⟨ENNReal.toReal_nonneg,cap⟩
    ENNReal.ofReal_toReal_le)

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] [ConnectedSpace X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ} {γ K : ℝ}
local notation "μ" => b.probability ν
local notation "P" => SuperTest ν g

namespace SuperTest
variable (hb : b.Smooth) (hg : g.val.Smooth)

/-- The pullback metric in (5.49), selected with a local instance only. -/
@[instance_reducible] def dualMetric (hp : 0 < γ) (hl : γ ≤ 1) : MetricSpace (SuperTest ν g) where
  dist := dualDistance hb hg γ
  dist_self v := Probe.dual_self γ (v.probe hb hg)
  dist_comm := dualDistance_comm hb hg γ
  dist_triangle := dualDistance_triangle hb hg hp
  eq_of_dist_eq_zero := (dualDistance_eq_zero hb hg hp hl _ _).mp

/-- The Lipschitz seminorm of the super-potential in the dual metric. -/
def dualSeminorm (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hp : 0 < γ) (hl : γ ≤ 1) (f : X → ℝ) : ℝ≥0∞ :=
  letI := dualMetric (ν := ν) hb hg hp hl
  holderSeminorm 1 (fun v : SuperTest ν g => v.potential f)

theorem dualSeminorm_le_iff (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) :
    dualSeminorm hb hg ν hp hl f ≤ ENNReal.ofReal K ↔
    ∀ v z : P, |v.potential f - z.potential f| ≤ K * dualDistance hb hg γ v z := by
  let := dualMetric (ν := ν) hb hg hp hl
  unfold dualSeminorm
  rw [holderSeminorm_le_iff hk]
  simp only [HolderBound, Real.rpow_one]
  rfl

end SuperTest

namespace SuperEstimates
open SuperTest
variable {w : a.Partition} {s : ModulusConstants} {hb : b.Smooth} {hg : g.val.Smooth}
    {sol : ChartSolution ν g u f} (est : SuperEstimates w s hb hg sol)

include est

/-- The prescribed-exponent result expressed with mathlib's two predicates. -/
theorem lipschitz_iff (hp : 0 < γ) (hl : γ ≤ 1) (M : ℝ≥0) :
    letI := dualMetric (ν := ν) hb hg hp hl
    LipschitzWith M (fun v : P => v.potential f) ↔
      ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderWith M (NNReal.mk γ hp.le) v := by
  let := dualMetric (ν := ν) hb hg hp hl
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq, ← HolderBound.iff_holderWith hp]
  exact (est.prescribed hp hl M.coe_nonneg).symm

theorem dualSeminorm_le (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) :
    dualSeminorm hb hg ν hp hl f ≤ ENNReal.ofReal K ↔
      ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v :=
  (dualSeminorm_le_iff hb hg hp hl hk).trans (est.prescribed hp hl hk).symm

/-- The infimum over all representatives and the supremum over pairs
of tests agree. This includes weak solutions without a continuous representative. -/
theorem bestBound_eq_dualSeminorm (hp : 0 < γ) (hl : γ ≤ 1) :
    bestBound (fun K => ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) =
      dualSeminorm hb hg ν hp hl f :=
  bestBound_eq_of_iff fun _ hk => est.dualSeminorm_le hp hl hk

/-- Equality of the two suprema of difference quotients for any given
continuous representative, including the case of infinite seminorms. -/
theorem quotient_identity (hp : 0 < γ) (hl : γ ≤ 1) {v : C(X,ℝ)}
    (hv : ⇑v =ᵐ[μ] u) :
    holderSeminorm γ v = dualSeminorm hb hg ν hp hl f := by
  rw [← est.bestBound_eq_dualSeminorm hp hl]
  symm
  apply bestBound_eq_of_iff
  intro K hk
  rw [holderSeminorm_le_iff hk]
  refine ⟨fun h => ⟨v,hv,h⟩, ?_⟩
  rintro ⟨r,hr,cap⟩
  rwa [Measure.eq_of_ae_eq (hr.trans hv.symm) r.continuous v.continuous] at cap

/-- A finite optimal constant gives a unique continuous representative at
that very constant. The hypothesis is essential since `∞.toReal = 0`. -/
theorem sharp_attained (hp : 0 < γ) (hl : γ ≤ 1)
    (fin : dualSeminorm hb hg ν hp hl f ≠ ∞) :
    ∃! v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ (dualSeminorm hb hg ν hp hl f).toReal v := by
  obtain ⟨v,hv,cap⟩ := (est.dualSeminorm_le hp hl ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal fin).symm.le
  refine ⟨v,⟨hv,cap⟩,fun r hr => ?_⟩
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq (hr.1.trans hv.symm) r.continuous v.continuous)

theorem dualSeminorm_eq_top_iff (hp : 0 < γ) (hl : γ ≤ 1) :
    dualSeminorm hb hg ν hp hl f = ∞ ↔
      ¬ ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ ∃ K : ℝ, 0 ≤ K ∧ HolderBound γ K v := by
  constructor
  · rintro ht ⟨v,hv,K,hk,h⟩
    exact ((est.dualSeminorm_le hp hl hk).mpr ⟨v,hv,h⟩).trans_lt ENNReal.ofReal_lt_top
      |>.ne ht
  · intro h
    by_contra fin
    obtain ⟨v,⟨hv,cap⟩,_⟩ := est.sharp_attained hp hl fin
    exact h ⟨v,hv,_,ENNReal.toReal_nonneg,cap⟩

end SuperEstimates
end LCMA
