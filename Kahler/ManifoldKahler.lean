module

public import Kahler.ManifoldHermitian
public import Kahler.FormPotential
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Kähler data and real test functions on the manifold atlas

Positivity and the change of coordinates come from the tangent form.
A local primitive is a separate hypothesis and need only be defined
near each point of each chart. The original real differentiability
order of a scalar is preserved on the selected finite subcover.
-/
@[expose] public section
namespace Kahler
open Set
open scoped Manifold ContDiff

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M]

theorem HermitianField.locallyKahler [DecidableEq ι] (h : HermitianField ι M)
    (hprim : (ComplexCover.of_manifold ι M).LocalGram h.toForm.coeff) :
    h.toForm.LocallyKahler where
  positive _ _ hy := h.coeff_posDef hy
  primitive := hprim

namespace ComplexCover
local notation "W" => (ι → ℂ)
local notation "A" => of_manifold ι M

theorem regular_of_contMDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} (hk : k ≤ ∞) {f : M → F} (hf : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,F) k f)
    (i : centers ι M) : ContDiffOn ℝ k (f ∘ (A).e i) ((A).e i).source :=
  (hf.comp_contMDiffOn ((of_manifold_smooth ι M i).of_le hk)).contDiffOn

theorem contMDiff_of_regular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} (hk : k ≤ ∞) {f : M → F}
    (hf : ∀ i, ContDiffOn ℝ k (f ∘ (A).e i) ((A).e i).source) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,F) k f := by
  let := realManifold ι M
  intro x
  let i := (A).index x
  have d : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ ((A).e i).symm ((A).e i).target :=
    contMDiffOn_chart (x := i.val)
  have c := (contMDiffOn_iff_contDiffOn.mpr (hf i)).comp (d.of_le hk) ((A).e i).mapsTo_symm
  have df := c.congr (f₁ := f) fun _ hy => congrArg f (((A).e i).right_inv hy).symm
  exact df.contMDiffAt (((A).e i).open_target.mem_nhds ((A).mem x))

theorem test4_of_contMDiff {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) 4 φ) :
    φ ∈ (A).Test4 :=
  regular_of_contMDiff (by simp) hφ

theorem smoothScalar_of_contMDiff {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) ∞ φ) :
    (A).SmoothScalar φ :=
  regular_of_contMDiff le_rfl hφ

theorem test4_iff_contMDiff {φ : M → ℝ} :
    φ ∈ (A).Test4 ↔ ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) 4 φ :=
  ⟨fun h => contMDiff_of_regular (by simp) h, test4_of_contMDiff⟩

theorem smoothScalar_iff_contMDiff {φ : M → ℝ} :
    (A).SmoothScalar φ ↔ ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) ∞ φ :=
  ⟨fun h => contMDiff_of_regular le_rfl h, smoothScalar_of_contMDiff⟩

end ComplexCover
end Kahler
