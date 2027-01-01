module

public import Kahler.Energy.CoverAubinCocycle
public import Kahler.CoverKernel

/-! # Uniqueness on an Aubin–Mabuchi energy slice

Equality of the two endpoint means of the potential difference makes
the mean constant all along the affine segment. At one interior point
its derivative detects the whole Dirichlet energy of the difference.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.Represents
open MeasureTheory Set
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (h : b.Represents u φ) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (b.energyFamily a.cutoffs ν)) (k : b.Represents v ψ)
  (energy : b.aubinMabuchi ν u φ = b.aubinMabuchi ν v ψ)

include h hp k energy

/-- Equality in the monotonicity of the Monge–Ampère measure, with
the additive constant fixed by equality of energies. -/
theorem eq_of_endpoint_means
    (same : (∫ x, (ψ - φ) x ∂u.probability ν) = ∫ x, (ψ - φ) x ∂v.probability ν) :
    φ = ψ := by
  have d := h.diff k
  have eq := h.aubinMabuchi_cocycle a.cutoffs ν k
  rw [energy, sub_self] at eq
  have bounds := d.energy_bounds a.cutoffs ν
  rw [← eq, same] at bounds
  have mono := (d.segmentMean_antitone a.cutoffs ν).2
  have zero (t : ℝ) (ht : t ∈ Icc 0 1) : u.segmentMean ν v (ψ - φ) t = 0 := by
    have hi := mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    have lo := mono ht (right_mem_Icc.mpr zero_le_one) ht.2
    simp only [segmentMean, segment_zero, segment_one, same] at hi lo
    exact le_antisymm (hi.trans bounds.1) (bounds.2.trans lo)
  obtain ⟨t,ht⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  have inside : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have der := d.segmentMean_deriv a.cutoffs ν (a.continuous_test d.twice) ht
  have flat : HasDerivAt (u.segmentMean ν v (ψ - φ)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact zero s (Ioo_subset_Icc_self hs)
  have dir := der.unique flat
  rw [(u.segment v t).pairing_self a.cutoffs ν d.twice, neg_eq_zero] at dir
  exact (sub_eq_zero.mp (funext ((h.between k inside).zero_of_dirichlet ν hp
    d.twice (zero t inside) dir))).symm

/-- Uniqueness for equal normalized Monge–Ampère measures. -/
theorem eq_of_probability (same : u.probability ν = v.probability ν) : φ = ψ :=
  h.eq_of_endpoint_means ν hp k energy (by rw [same])

theorem eq_of_metric (metric : ∀ i y, y ∈ (a.e i).source → u.metric i y = v.metric i y) :
    φ = ψ := by
  apply h.eq_of_probability ν hp k energy
  have eq : b.ratio u = b.ratio v := by
    funext x
    rw [← a.point_eq x, b.ratio_log u (a.point_mem x), b.ratio_log v (a.point_mem x),
      metric _ _ (a.point_mem x)]
  rw [h.probability_ratio a.cutoffs ν, k.probability_ratio a.cutoffs ν, eq]

end Kahler.ComplexCover.Potential.Represents
