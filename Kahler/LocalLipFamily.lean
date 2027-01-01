module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Ring.Real

/-! # Locally uniform Lipschitz constants on a compact domain

Work on the compact space of pairs. Near the diagonal use the given
Lipschitz estimates. Off the diagonal the distance in the denominator
is positive, so joint continuity alone suffices.
-/
@[expose] public section
namespace Kahler
open Filter Set
open scoped Topology NNReal

variable {A X Y : Type*} [TopologicalSpace A] [MetricSpace X] [CompactSpace X] [MetricSpace Y]

theorem lipschitz_family {f : A → X → Y} (cont : Continuous (fun p : A × X => f p.1 p.2))
    (loc : ∀ a x, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0,
      ∀ b ∈ U, LipschitzOnWith K (f b) V) :
    ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (f b) := by
  intro a
  have near (p : X × X) : ∃ K : ℝ≥0, ∀ᶠ z : A × X × X in 𝓝 (a,p),
      dist (f z.1 z.2.1) (f z.1 z.2.2) ≤ (K : ℝ) * dist z.2.1 z.2.2 := by
    obtain ⟨x,y⟩ := p
    by_cases eq : x = y
    · subst y
      obtain ⟨U,hu,V,hv,K,h⟩ := loc a x
      refine ⟨K, ?_⟩
      rw [nhds_prod_eq, nhds_prod_eq]
      filter_upwards [prod_mem_prod hu (prod_mem_prod hv hv)] with z hz
      exact (h _ hz.1).dist_le_mul _ hz.2.1 _ hz.2.2
    have pos := dist_pos.mpr eq
    obtain ⟨k,hk⟩ := exists_gt (dist (f a x) (f a y) / dist x y)
    refine ⟨⟨k, (div_nonneg dist_nonneg pos.le).trans hk.le⟩, ?_⟩
    have cf : Continuous (fun z : A × X × X => dist (f z.1 z.2.1) (f z.1 z.2.2)) :=
      (cont.comp (continuous_fst.prodMk continuous_snd.fst)).dist
        (cont.comp (continuous_fst.prodMk continuous_snd.snd))
    have cd : Continuous (fun z : A × X × X => k * dist z.2.1 z.2.2) :=
      continuous_const.mul (continuous_snd.fst.dist continuous_snd.snd)
    exact (cf.continuousAt.eventually_lt cd.continuousAt ((div_lt_iff₀ pos).mp hk)).mono
      fun _ h => h.le
  -- Compactness unifies the parameter neighbourhood and the lower
  -- threshold for the Lipschitz constant at the same time.
  let l := (atTop : Filter ℝ≥0) ×ˢ 𝓝 a
  have all : ∀ᶠ z : (ℝ≥0 × A) × X × X in l ×ˢ 𝓝ˢ (univ : Set (X × X)),
      dist (f z.1.2 z.2.1) (f z.1.2 z.2.2) ≤ (z.1.1 : ℝ) * dist z.2.1 z.2.2 := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro p _
    obtain ⟨K,h⟩ := near p
    rw [nhds_prod_eq] at h
    have coord : Tendsto (fun z : (ℝ≥0 × A) × X × X => (z.1.2,z.2)) (l ×ˢ 𝓝 p)
        (𝓝 a ×ˢ 𝓝 p) := tendsto_fst.snd.prodMk tendsto_snd
    filter_upwards [coord.eventually h, tendsto_fst.fst.eventually (eventually_ge_atTop K)]
      with z hz hK
    exact hz.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hK) dist_nonneg)
  obtain ⟨K,hK⟩ := all.curry.curry.exists
  refine ⟨K,hK.mono fun b hb => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  exact hb.self_of_nhdsSet (x,y) (mem_univ _)

end Kahler
