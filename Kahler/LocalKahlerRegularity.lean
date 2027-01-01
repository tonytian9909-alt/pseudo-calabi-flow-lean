module

public import Kahler.LocalKahler
public import Kahler.CompatibleRegularity

/-! # Regularity on compatible covers and the local potential atlas

The parameter domain need not be open. Keeping the parameters fixed
in every change of chart also preserves joint regularity at endpoints.
The background and all its perturbed slices use the same finite atlas.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter
open scoped Topology ContDiff ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
 

namespace Form.LocallyKahler
variable [DecidableEq ι] [CompactSpace M] {G : a.Form} (h : G.LocallyKahler)

/-- The finite potential atlas imposes exactly the original fourth-order
regularity and positivity conditions, even on charts omitted from the atlas. -/
theorem admissible_iff {φ : M → ℝ} : h.potential.admissible φ ↔
    φ ∈ a.Test4 ∧ ∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian φ i y).PosDef := by
  constructor
  · rintro ⟨u,p⟩
    exact ⟨h.compatible.test4_iff.mp p.smooth, fun _ _ hy => h.positive_of_represented p hy⟩
  · rintro ⟨reg,pos⟩
    exact (h.represented_iff reg).mpr pos

/-- For instance, take the positive-time domain and a family of flow potentials. -/
theorem smooth_slices {D : Set P} {u : P → M → ℝ}
    (reg : ∀ j, ContDiffOn ℝ ∞ (fun z : P × (ι → ℂ) => u z.1 (h.atlas.e j z.2))
      (D ×ˢ (h.atlas.e j).source))
    (pos : ∀ p ∈ D, h.potential.admissible (u p)) :
    ∀ p ∈ D, a.SmoothScalar (u p) ∧
      ∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian (u p) i y).PosDef := by
  intro p hp
  exact ⟨regular_slice (u := u) ((h.compatible.joint_iff le_rfl D u).mp reg) hp,
    (h.admissible_iff.mp (pos p hp)).2⟩

end Form.LocallyKahler
end Kahler.ComplexCover
