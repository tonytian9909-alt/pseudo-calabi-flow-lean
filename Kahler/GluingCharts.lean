module

public import Kahler.ComplexCover
public import Kahler.ChartTranslationLip
public import Kahler.HolderSpaces.LittleRealization
public import Kahler.HolderSpaces.LittleSmoothFamily
import Kahler.HolderSpaces.LittleGluing

/-! # Smoothness of little Hölder families in local charts

On the image of each compact coordinate patch the inverse chart is
Lipschitz. Pull back the local family along this fixed inverse, then
glue in the ambient metric. The patches may vary point by point.
-/
@[expose] public section
namespace Kahler
open Set Little Filter
open scoped Topology ContDiff

variable {W X P B : Type*} [MetricSpace W] [MetricSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Transfer a smooth family from a compact chart patch to its image. -/
theorem ChartBiLip.smoothFamilyAt_image {e : OpenPartialHomeomorph W X} (lip : ChartBiLip e)
    {D : Set W} [CompactSpace ↥D] [CompactSpace ↥(e '' D)] (sub : D ⊆ e.source)
    {β : ℝ} (hb : 0 < β) {f : P → X → B} {p : P}
    (h : SmoothFamilyAt β (fun b (z : D) => f b (e z)) p) :
    SmoothFamilyAt β (fun b (x : e '' D) => f b x) p := by
  have tgt : e '' D ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (sub hz)
  have loc : LocallyLipschitzOn (e '' D) e.symm := by
    intro x hx
    obtain ⟨C, s, hs, l⟩ := lip.2 x (tgt hx)
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, l⟩
  obtain ⟨C, hl⟩ := loc.exists_lipschitzOnWith_of_compact
    (isCompact_iff_compactSpace.mpr inferInstance)
  have back : MapsTo e.symm (e '' D) D := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.left_inv (sub hz)]
  let g : ↥(e '' D) → ↥D := fun x => ⟨e.symm x, back x.property⟩
  have lg : LipschitzWith C g := fun x y => hl x.property y.property
  refine (h.pullback hb lg).congr (Eventually.of_forall fun b x => ?_)
  exact congrArg (f b) (e.right_inv (tgt x.property))

namespace ComplexCover

variable {I κ F : Type*} [Fintype I] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ComplexCover I κ X}

/-- It suffices to check one chart at each point, with a parameter
neighborhood and a compact coordinate patch chosen at that point. -/
theorem smoothAt_of_charts (r : Realization X F) (lip : ∀ i, ChartBiLip (a.e i))
    {u : P → F} {p : P}
    (loc : ∀ x : X, ∃ D : Set (I → ℂ), ∃ _ : CompactSpace ↥D,
      D ⊆ (a.e (a.index x)).source ∧ D ∈ 𝓝 (a.point x) ∧
        SmoothFamilyAt r.β (fun b (z : D) => r.ev (a.e (a.index x) z) (u b)) p) :
    ContDiffAt ℝ ∞ u p := by
  apply r.equiv.comp_contDiffAt_iff.mp
  apply smoothAt_of_restrict r.pos r.lt
  intro x
  obtain ⟨D, inst, sub, hx, h⟩ := loc x
  let e := a.e (a.index x)
  have : CompactSpace ↥(e '' D) := isCompact_iff_compactSpace.mp
    ((isCompact_iff_compactSpace.mpr inst).image_of_continuousOn (e.continuousOn.mono sub))
  have near := (a.e (a.index x)).image_mem_nhds (a.point_mem x) hx
  rw [a.point_eq] at near
  refine ⟨e '' D, inferInstance, near, ?_⟩
  exact (lip _).smoothFamilyAt_image sub r.pos (f := fun b y => r.ev y (u b)) h

end ComplexCover
end Kahler
