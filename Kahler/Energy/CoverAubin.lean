module

public import Kahler.Energy.CoverAubinComparison
public import Kahler.Energy.CoverAubinScalar

/-! # Sharp comparison of Aubin's functionals and the moving gradient

The two endpoint means are computed against the actual normalized volumes
of the chart potentials. No normalization of the global potential is imposed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.Represents
open Set MeasureTheory TimeIntegral Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ f : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : b.Represents u φ)

include w h

/-- First variation of the moving integral of any fixed continuous test. -/
theorem segmentMean_deriv (hf : Continuous f) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (b.segmentMean ν u f) (-(b.segment u t).pairing ν f φ) t := by
  let ρ := b.segmentDensity u
  let z := fun r x => ρ r x * f x
  let dz := fun r x => speed ρ r x * f x
  have it : t ∈ interior (Icc (0:ℝ) 1) := by rwa [interior_Icc]
  have ds := b.segmentDensity_chart u
  have cs := a.time_continuousOn (φ := ρ) (I := Icc 0 1) (fun i => (ds i).continuousOn)
  have reg := a.time_regular (φ := ρ) (I := Icc 0 1)
    (fun i => (ds i).mono (prod_mono interior_subset Subset.rfl))
  have cz : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ univ) :=
    cs.mul (hf.comp continuous_snd).continuousOn
  have cd : ContinuousOn (Function.uncurry dz) (interior (Icc 0 1) ×ˢ univ) :=
    reg.2.1.mul (hf.comp continuous_snd).continuousOn
  have e : -(b.segment u t).pairing ν f φ = ∫ x, dz t x ∂b.probability ν := by
    rw [pairing, neg_neg, (h.segment (Ioo_subset_Icc_self ht)).probability_ratio w ν,
      integral_exp_density (b.continuous_ratio _)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    unfold dz speed ρ
    rw [(h.segment_deriv ht x).deriv, segmentDensity, mul_assoc, mul_comm _ (f x)]
  rw [e]
  refine (integral_deriv (g := dz) cz cd
    (fun r hr x => (reg.2.2 r hr x).hasDerivAt.mul_const (f x)) it).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp it] with r hr
  rw [segmentMean, (h.segment hr).probability_ratio w ν, integral_exp_density (b.continuous_ratio _)]
  rfl

/-- With E the Aubin–Mabuchi primitive, J = mean₀ φ − E and I − J = E − mean₁ φ. -/
theorem aubin_bounds (hn : 0 < Fintype.card ι) :
    let J := (∫ x, φ x ∂b.probability ν) - b.aubinMabuchi ν u φ
    let gap := b.aubinMabuchi ν u φ - (∫ x, φ x ∂u.probability ν)
    J ≤ (Fintype.card ι : ℝ) * gap ∧ gap ≤ (Fintype.card ι : ℝ) * J ∧
      u.dirichlet ν φ ≤ (Fintype.card ι + 1 : ℝ) * gap := by
  have hp : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  let q := fun t => (b.segment u t).dirichlet ν φ
  have scale : Aubin.Scaling (Fintype.card ι) q :=
    fun _ _ _ hs ht hθ lo hi => h.segment_compare w ν hp hs ht hθ lo hi
  have deriv (t) (ht : t ∈ Ioo 0 1) : HasDerivAt (b.segmentMean ν u φ) (-q t) t := by
    rw [show q t = _ from ((b.segment u t).pairing_self w ν hp).symm]
    exact h.segmentMean_deriv w ν (a.continuous_test hp) ht
  simpa only [q, aubinMabuchi, segmentMean, segment_zero, segment_one] using
    Aubin.comparison hn (h.segmentMean_antitone w ν).1 deriv scale

end Kahler.ComplexCover.Potential.Represents
