module

public import Kahler.Energy.CoverAubinCocycleIntegral
public import Kahler.Energy.CoverAubinCocycleSegment
import Mathlib.Tactic.Ring

/-! # Cocycle identity for ordinary Aubin–Mabuchi energy

Contract the segment from u to v to its origin b. The derivative along
the segment of the radial integral equals the radial derivative of the
tangential integral by Green symmetry. The trace bound needed for
differentiation is integrated, so no common ellipticity constant enters.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.Represents
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : b.Represents u φ) (k : b.Represents v ψ)

include w h k

theorem aubinMabuchi_cocycle :
    b.aubinMabuchi ν v ψ - b.aubinMabuchi ν u φ = u.aubinMabuchi ν v (ψ - φ) := by
  let δ := ψ - φ
  let χ (t : ℝ) := (1 - t) • φ + t • ψ
  let F (t s : ℝ) := b.segmentMean ν (u.segment v t) (χ t) s
  let G (t s : ℝ) := s * b.segmentMean ν (u.segment v t) δ s
  let D (t s : ℝ) := b.segmentMean ν (u.segment v t) δ s -
    (b.segment (u.segment v t) s).pairing ν (s • δ) (χ t)
  have cf := a.continuous_test h.twice
  have cg := a.continuous_test k.twice
  have cd : Continuous δ := cg.sub cf
  have radial {t} (ht : t ∈ Icc 0 1) : b.Represents (u.segment v t) (χ t) := h.between k ht
  have side {s} (hs : s ∈ Icc 0 1) :
      (b.segment u s).Represents (b.segment v s) (s • δ) := by
    unfold δ
    rw [smul_sub]
    exact (h.segment hs).diff (k.segment hs)
  have swap {s t} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      F t s = (b.segment u s).segmentMean ν (b.segment v s) (χ t) t := by
    unfold F segmentMean
    rw [b.segment_swap u v hs ht]
  have fs (t) (ht : t ∈ Icc 0 1) : ContinuousOn (F t) (Icc 0 1) :=
    (radial ht).segmentMean_continuous w ν (a.continuous_test (radial ht).twice)
  have ft (s) (hs : s ∈ Ioo 0 1) : ContinuousOn (fun t => F t s) (Icc 0 1) := by
    have j := side (Ioo_subset_Icc_self hs)
    have l := j.segmentMean_continuous w ν cf
    have r := j.segmentMean_continuous w ν cg
    refine ((((continuousOn_const (c := (1:ℝ))).sub continuousOn_id).mul l).add
      (continuousOn_id.mul r)).congr fun t ht => ?_
    rw [swap (Ioo_subset_Icc_self hs) ht]
    exact (b.segment u s).segmentMean_linear ν _ cf cg (1 - t) t t
  have gs (t) (ht : t ∈ Ioo 0 1) : ContinuousOn (G t) (Icc 0 1) :=
    continuousOn_id.mul ((radial (Ioo_subset_Icc_self ht)).segmentMean_continuous w ν cd)
  have edge : (fun t => G t 1 - G t 0) = u.segmentMean ν v δ := by
    funext t
    simp only [G, segmentMean, one_mul, zero_mul, sub_zero, segment_one]
  have ge : ContinuousOn (fun t => G t 1 - G t 0) (Icc 0 1) :=
    edge.symm ▸ (h.diff k).segmentMean_continuous w ν cd
  have dt (t) (ht : t ∈ Ioo 0 1) (s) (hs : s ∈ Ioo 0 1) :
      HasDerivAt (fun r => F r s) (D t s) t := by
    have is := Ioo_subset_Icc_self hs
    have it := Ioo_subset_Icc_self ht
    have e := (side is).varying_deriv w ν h.twice k.twice ht
    unfold D segmentMean
    rw [b.segment_swap u v is it]
    apply e.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact swap is (Ioo_subset_Icc_self hr)
  have ds (t) (ht : t ∈ Ioo 0 1) (s) (hs : s ∈ Ioo 0 1) :
      HasDerivAt (G t) (D t s) s := by
    have e := (radial (Ioo_subset_Icc_self ht)).segmentMean_deriv w ν cd hs
    unfold D
    rw [pairing_smul]
    convert (hasDerivAt_id' s).mul e using 1
    ring
  obtain ⟨P, hp⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨Q, hq⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have boundF (t) (ht : t ∈ Icc 0 1) (s) (_ : s ∈ Ioo 0 1) : ‖F t s‖ ≤ P + Q := by
    apply segmentMean_bound
    intro x
    refine (norm_add_le _ _).trans ?_
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans
      (hp x (mem_univ _))) ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hq x (mem_univ _)))
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn cd.continuousOn
  have cb (x) : ‖δ x‖ ≤ max B 0 := (hb x (mem_univ _)).trans (le_max_left _ _)
  have boundD (t) (ht : t ∈ Ioo 0 1) (s) (hs : s ∈ Ioo 0 1) :
      ‖D t s‖ ≤ max B 0 + max B 0 * (2 * Fintype.card ι) :=
    (norm_sub_le _ _).trans (add_le_add (b.segmentMean_bound ν _ _ cb)
      ((radial (Ioo_subset_Icc_self ht)).pairing_bound w ν (Ioo_subset_Icc_self hs)
        (le_max_right _ _) cb))
  have e := Aubin.square_integral fs ft gs ge boundF dt ds boundD
  rw [edge] at e
  simpa only [F, χ, δ, segment_one, segment_zero, sub_self, zero_smul, one_smul,
    zero_add, add_zero, sub_zero, aubinMabuchi] using e

end Kahler.ComplexCover.Potential.Represents
