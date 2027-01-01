module

public import Kahler.HolderSpaces.LittleRealization
public import Kahler.ChartTranslationLip
public import Kahler.SmoothJet
public import Kahler.HolderSpaces.LittleAlgebra
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.NormNum

/-! # Interior cutoffs and restriction of a forcing term to a chart -/
@[expose] public section
namespace Kahler
open Set Filter Function
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K U D : Set W}

theorem Schauder.cutoff [FiniteDimensional ℝ W] (hk : IsCompact K) (op : IsOpen U)
    (sub : K ⊆ U) :
    ∃ D : Set W, IsCompact D ∧ D ⊆ U ∧ D ⊆ closure (interior D) ∧
      ∃ χ : W → ℝ, ContDiff ℝ 3 χ ∧ tsupport χ ⊆ interior D ∧
        ∀ x ∈ K, χ =ᶠ[𝓝 x] (1 : W → ℝ) := by
  obtain ⟨V,hV,kV,sV,cV⟩ := exists_open_between_and_isCompact_closure hk op sub
  obtain ⟨A,hA,kA,sA,_⟩ := exists_open_between_and_isCompact_closure hk hV kV
  obtain ⟨B,hB,kB,sB,_⟩ := exists_open_between_and_isCompact_closure hk hA kA
  obtain ⟨χ,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 3) hA isClosed_closure sB
  have vi : V ⊆ interior (closure V) := interior_maximal subset_closure hV
  refine ⟨closure V,cV,sV,closure_mono vi,χ,sm,?_,fun x hx => ?_⟩
  · exact (closure_mono supp.subset).trans (sA.trans vi)
  exact (hB.eventually_mem (kB hx)).mono fun y hy => (one y).mp (subset_closure hy)


namespace Little
variable {X F B : Type*} [MetricSpace X] [CompactSpace X] [CompactSpace ↥D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {β : ℝ}

omit [NormedSpace ℝ W] in
theorem continuousOn_evaluate {p : ℝ → Space β ↥D B} {g : ℝ → W → B}
    {J : Set ℝ} (cp : ContinuousOn p J)
    (eq : ∀ t ∈ J, ∀ x : D, g t x = ev x (p t)) :
    ContinuousOn (uncurry g) (J ×ˢ D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let m (z : ↥(J ×ˢ D)) : J × D := (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
  have cm : Continuous m :=
    (continuous_subtypeVal.fst.subtype_mk _).prodMk (continuous_subtypeVal.snd.subtype_mk _)
  have joint := (Little.continuous_iff.mp (continuousOn_iff_continuous_domRestrict.mp cp)).1
  exact (joint.comp cm).congr (fun z => (eq z.val.1 z.property.1 (m z).2).symm)

theorem Realization.restrict_mul (r : Realization X F) {e : OpenPartialHomeomorph W X}
    (h : ChartBiLip e) (sub : D ⊆ e.source) {χ : W → ℝ} (sm : ContDiff ℝ 3 χ) :
    ∃ R : F →L[ℝ] Space r.β ↥D ℝ,
      ∀ f, ∀ x : D, Little.ev x (R f) = χ x * r.ev (e x) f := by
  have compact : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  have lip : LocallyLipschitzOn D e := by
    intro x hx
    obtain ⟨L,s,hs,hL⟩ := h.1 x (sub hx)
    exact ⟨L,s,mem_nhdsWithin_of_mem_nhds hs,hL⟩
  obtain ⟨L,hL⟩ := lip.exists_lipschitzOnWith_of_compact compact
  let a : Space r.β X ℝ →ₗ[ℝ] Space r.β ↥D ℝ :=
    { toFun := pull r.pos hL.to_restrict
      map_add' := fun u v => Little.sep _ _ fun x => by simp
      map_smul' := fun k v => Little.sep _ _ fun x => by simp }
  let A := a.mkContinuous _ (norm_pull_le r.pos hL.to_restrict)
  let z := Jet.field r.pos r.lt compact isOpen_univ (subset_univ D)
    (sm.of_le (m := 1) (by norm_num)).contDiffOn
  exact ⟨(Little.mul z).comp (A.comp r.equiv.toContinuousLinearMap),fun _ _ => rfl⟩

end Little
end Kahler
