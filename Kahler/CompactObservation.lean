module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform smallness on compact families detected by pointwise observations -/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology

variable {H X : Type*} [TopologicalSpace H] {K : Set H} {f : H → X → ℝ}

/-- A continuous size on a compact set is uniformly small wherever
all observations are uniformly small, provided it vanishes on their
common zero set. The observations need not separate other fibres. -/
theorem small_on_compact_of_zero (compact : IsCompact K)
    (cont : ∀ x, ContinuousOn (fun h => f h x) K)
    {size : H → ℝ} (hs : Continuous size)
    (zero : ∀ h ∈ K, (∀ x, f h x = 0) → size h = 0) {η : ℝ} (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ h ∈ K, (∀ x, |f h x| ≤ d) → size h < η := by
  let bad := K ∩ size ⁻¹' Ici η
  have cb : IsCompact bad := compact.inter_right (isClosed_Ici.preimage hs)
  have closed : IsClosed (f '' bad) :=
    (cb.image_of_continuousOn ((continuousOn_pi.mpr cont).mono inter_subset_left)).isClosed
  by_contra! fail
  choose a mem bound large using fun j : ℕ => fail (1 / ((j : ℝ) + 1)) (by positivity)
  have lim : Tendsto (fun j => f (a j)) atTop (𝓝 (0 : X → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun j => bound j x)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h,⟨hk,hh⟩,eq⟩ := closed.mem_of_tendsto lim
    (Eventually.of_forall fun j => mem_image_of_mem f (show a j ∈ bad from ⟨mem j,large j⟩))
  exact he.not_ge ((show η ≤ size h from hh).trans_eq (zero h hk (congrFun eq)))

end Kahler
