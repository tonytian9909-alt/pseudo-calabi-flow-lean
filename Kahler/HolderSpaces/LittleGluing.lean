module

public import Kahler.HolderSpaces.LittleHolder
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Kahler.HolderSpaces.LittleExtension
import Kahler.HolderSpaces.LittleGap
import Kahler.HolderSpaces.LittlePullback
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! # Smooth families from local restrictions in the little Hölder norm

Cutoffs supported inside the compact patches permit bounded linear
extension by zero. Combining two cutoffs by `f + g - f*g` preserves the
value one wherever either cutoff is one. Compact induction then gives
the result without requiring compatible extensions away from the patches.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Filter Metric
open scoped Topology ContDiff

variable {X P B : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {β : ℝ} {u : P → Space β X B} {p : P}

private def times (ρ : Space β X ℝ) : Space β X B →L[ℝ] Space β X B :=
  bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ρ

private theorem ev_times (ρ : Space β X ℝ) (v : Space β X B) (x : X) :
    ev x (times ρ v) = ev x ρ • ev x v := rfl

private theorem smoothAt_cutoff (hb : 0 < β) {D : Set X} [CompactSpace ↥D]
    {v : P → Space β ↥D B} (smooth : ContDiffAt ℝ ∞ v p)
    (eq : ∀ᶠ b in 𝓝 p, ∀ z : D, ev z (v b) = ev z.val (u b))
    {K : Set X} (hk : IsCompact K) (sub : K ⊆ interior D)
    {ρ : Space β X ℝ} (off : ∀ x ∉ K, ev x ρ = 0) :
    ContDiffAt ℝ ∞ (fun b => times ρ (u b)) p := by
  let r := pull hb (isometry_subtypeVal (s := D)).lipschitzWith ρ
  have supp (w : Space β ↥D B) : times r w ∈ supported β D K B := by
    intro z hz
    rw [ev_times, show ev z r = ev z.val ρ from rfl, off _ hz, zero_smul]
  let cut := (times r).codRestrict (supported β D K B) supp
  have lip : ChartBiLip (OpenPartialHomeomorph.refl X) :=
    ⟨fun _ _ => ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩,
     fun _ _ => ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩⟩
  have src : D ⊆ (OpenPartialHomeomorph.refl X).source := subset_univ _
  obtain ⟨T, val, out⟩ := extension_exists (B := B) hb lip hk sub src
  apply ((T.comp cut).contDiff.contDiffAt.comp p smooth).congr_of_eventuallyEq
  filter_upwards [eq] with b he
  apply sep
  intro x
  rw [ev_times]
  by_cases hx : x ∈ D
  · let z : D := ⟨x,hx⟩
    refine Eq.trans ?_ (val (cut (v b)) z).symm
    exact congrArg (ev x ρ • ·) (he z).symm
  · have h : x ∉ K := fun h => hx (interior_subset (sub h))
    rw [off x h, zero_smul]
    exact (out _ x (by simpa using h)).symm

/-- Smooth local families need agree with the given family only near the
parameter of interest. The parameter neighborhood may vary by patch. -/
theorem smoothAt_of_restrict (hb : 0 < β) (lt : β < 1)
    (loc : ∀ x : X, ∃ K : Set X, ∃ _ : CompactSpace ↥K, K ∈ 𝓝 x ∧
      ∃ v : P → Space β ↥K B, ContDiffAt ℝ ∞ v p ∧
        ∀ᶠ b in 𝓝 p, ∀ z : K, ev z (v b) = ev z.val (u b)) :
    ContDiffAt ℝ ∞ u p := by
  let good (s : Set X) := ∃ ρ : Space β X ℝ, (∀ x ∈ s, ev x ρ = 1) ∧
    ContDiffAt ℝ ∞ (fun b => times ρ (u b)) p
  have all : good univ := by
    refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
    · refine ⟨0, fun _ h => h.elim, ?_⟩
      have zero : times (B := B) (0 : Space β X ℝ) = 0 := map_zero _
      simp only [zero]
      exact contDiffAt_const
    · rintro _ _ sub ⟨ρ,h,d⟩
      exact ⟨ρ, fun x hx => h x (sub hx), d⟩
    · rintro _ _ ⟨ρ,hρ,dρ⟩ ⟨σ,hσ,dσ⟩
      refine ⟨ρ + σ - mul ρ σ, ?_, ?_⟩
      · intro x hx
        rw [map_sub, map_add, ev_mul]
        rcases hx with h | h <;> simp [hρ x, hσ x, h]
      · have prod := (times ρ).contDiff.contDiffAt.comp p dσ
        apply ((dρ.add dσ).sub prod).congr_of_eventuallyEq
        exact Eventually.of_forall fun b => by
          apply sep
          intro x
          simp only [Function.comp_apply, ev_times, map_sub, map_add,
            ev_mul, sub_smul, add_smul, mul_smul]
    · intro x _
      obtain ⟨D,inst,hx,v,d,eq⟩ := loc x
      obtain ⟨K,hk,hxK,sub⟩ := exists_compact_subset isOpen_interior
        (mem_interior_iff_mem_nhds.mpr hx)
      obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open isOpen_interior sub
      let ρ := ofLipschitz hb lt
        (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ K))
      refine ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxK), ρ, ?_,
        smoothAt_cutoff hb d eq isClosed_cthickening.isCompact hsub ?_⟩
      · intro y hy
        simp [ρ, thickenedIndicator_one hδ K hy]
      · intro y hy
        have hy' : y ∉ thickening δ K := fun h => hy (thickening_subset_cthickening _ _ h)
        simp [ρ, thickenedIndicator_zero hδ K hy']
  obtain ⟨ρ,h,d⟩ := all
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun b =>
    sep _ _ fun x => by rw [ev_times, h x (mem_univ x), one_smul])

end Kahler.Little
