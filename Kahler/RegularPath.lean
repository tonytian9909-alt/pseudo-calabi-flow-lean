module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Locality and time translation for paths of scalar fields

The state is continuous in the strong coordinates and differentiable
in the weaker space, including at the initial time. Joint derivatives
of the scalar fields are required only on the interior in time.
-/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology ContDiff

variable {H E F W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

def RegularPath (coord : H → E) (inc : E →L[ℝ] F) (chart : κ → H → W → ℝ)
    (U : κ → Set W) (n : WithTop ℕ∞) (φ : ℝ → H) (I : Set ℝ) : Prop :=
  ContinuousOn (coord ∘ φ) I ∧ DifferentiableOn ℝ (fun t => inc (coord (φ t))) I ∧
    ∀ i, ContDiffOn ℝ n (fun z : ℝ × W => chart i (φ z.1) z.2) (interior I ×ˢ U i)

namespace RegularPath

variable {coord : H → E} {inc : E →L[ℝ] F} {chart : κ → H → W → ℝ}
  {U : κ → Set W} {n : WithTop ℕ∞} {φ ψ : ℝ → H} {I J : Set ℝ}

theorem congr (h : RegularPath coord inc chart U n ψ I) (e : EqOn φ ψ I) :
    RegularPath coord inc chart U n φ I :=
  ⟨h.1.congr (fun _ ht => congrArg coord (e ht)),
    h.2.1.congr (fun _ ht => congrArg inc (congrArg coord (e ht))),
    fun i => (h.2.2 i).congr fun z hz =>
      congrArg (fun u => chart i u z.2) (e (interior_subset hz.1))⟩

theorem locality (h : ∀ t ∈ I, ∃ ψ J, RegularPath coord inc chart U n ψ J ∧
    J ∈ 𝓝[I] t ∧ EqOn φ ψ J) : RegularPath coord inc chart U n φ I := by
  have near (t : ℝ) (ht : t ∈ I) :
      ∃ J ∈ 𝓝[I] t, RegularPath coord inc chart U n φ J := by
    obtain ⟨_, J, reg, hj, eq⟩ := h t ht
    exact ⟨J, hj, reg.congr eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, hj, reg⟩ := near t ht
    exact (reg.1 t (mem_of_mem_nhdsWithin ht hj)).mono_of_mem_nhdsWithin hj
  · intro t ht
    obtain ⟨_, hj, reg⟩ := near t ht
    exact (reg.2.1 t (mem_of_mem_nhdsWithin ht hj)).mono_of_mem_nhdsWithin hj
  · rintro i ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨J, hj, reg⟩ := near t (interior_subset ht)
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht)] at hj
    apply (reg.2.2 i (t,y) ⟨mem_interior_iff_mem_nhds.mpr hj, hy⟩).mono_of_mem_nhdsWithin
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hj)) self_mem_nhdsWithin

/-- Restrict a translated path to any time set that maps into the original one. -/
theorem translate_of_mapsTo (h : RegularPath coord inc chart U n φ I) (b : ℝ)
    (ht : MapsTo (fun t => t + b) J I) :
    RegularPath coord inc chart U n (fun t => φ (t + b)) J := by
  have hi : MapsTo (fun t => t + b) (interior J) (interior I) :=
    (interior_mono (show J ⊆ (Homeomorph.addRight b) ⁻¹' I from ht)).trans
      (Homeomorph.addRight b).isOpenMap.interior_preimage_subset_preimage_interior
  refine ⟨h.1.comp (continuousOn_id.add continuousOn_const) ht,
    h.2.1.comp (differentiableOn_id.add (differentiableOn_const b)) ht, fun i => ?_⟩
  exact (h.2.2 i).comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd)
    (fun _ hz => ⟨hi hz.1, hz.2⟩)

theorem translate {s T : ℝ} (h : RegularPath coord inc chart U n φ (Ico s T)) (b : ℝ) :
    RegularPath coord inc chart U n (fun t => φ (t + b)) (Ico (s - b) (T - b)) :=
  h.translate_of_mapsTo b fun _ ht => ⟨sub_le_iff_le_add.mp ht.1, lt_sub_iff_add_lt.mp ht.2⟩

end RegularPath
end Kahler
