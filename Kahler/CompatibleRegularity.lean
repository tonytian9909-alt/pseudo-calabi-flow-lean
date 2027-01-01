module

public import Kahler.LinearizedTest
public import Kahler.RechartBounds

/-! # Regularity on compatible covers

The parameter domain need not be open. Keeping the parameters fixed
in every change of chart also preserves joint regularity at endpoints.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter
open scoped Topology ContDiff ComplexOrder

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {c : ComplexCover ι J M}
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to a parameter slice, including boundary slices. -/
theorem regular_slice {k : WithTop ℕ∞} {D : Set P} {u : P → M → F}
    (reg : ∀ i, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) {p : P} (hp : p ∈ D) :
    ∀ i, ContDiffOn ℝ k (u p ∘ a.e i) (a.e i).source := by
  intro i
  exact (reg i).comp (f := fun y => (p,y)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨hp,hy⟩)

namespace Compatible
variable (h : a.Compatible c)
include h

theorem joint {k : WithTop ℕ∞} (hk : k ≤ ∞) {D : Set P} {u : P → M → F}
    (reg : ∀ j, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (c.e j z.2))
      (D ×ˢ (c.e j).source)) :
    ∀ i, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source) := by
  rintro i ⟨p,y⟩ ⟨hp,hy⟩
  obtain ⟨j,hj⟩ := c.covers (a.e i y)
  let g := (c.e j).symm ∘ a.e i
  have hg : ContDiffAt ℝ ∞ g y := (h.transition_smooth i j).contDiffAt
    (((a.e i).isOpen_inter_preimage (c.e j).open_target).mem_nhds ⟨hy,hj⟩)
  have mem : (p,g y) ∈ D ×ˢ (c.e j).source := ⟨hp,(c.e j).map_target hj⟩
  have ch : ContDiffAt ℝ k (fun z : P × (ι → ℂ) => (z.1,g z.2)) (p,y) :=
    contDiffAt_fst.prodMk ((hg.of_le hk).comp (f := Prod.snd) (p,y) contDiffAt_snd)
  refine ((reg j _ mem).comp_of_preimage_mem_nhdsWithin (p,y) ch.contDiffWithinAt
    ?_).congr_of_eventuallyEq_of_mem ?_ ⟨hp,hy⟩
  · have src := ch.continuousAt.snd.eventually ((c.e j).open_source.eventually_mem mem.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds src] with z hz hsrc
    exact ⟨hz.1,hsrc⟩
  · have near := (continuousAt_snd (p := (p,y))).eventually
      (((a.e i).continuousAt hy).eventually ((c.e j).open_target.eventually_mem hj))
    filter_upwards [mem_nhdsWithin_of_mem_nhds near] with z hz
    exact congrArg (u z.1) ((c.e j).right_inv hz).symm

theorem joint_iff {k : WithTop ℕ∞} (hk : k ≤ ∞) (D : Set P) (u : P → M → F) :
    (∀ j, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (c.e j z.2))
      (D ×ˢ (c.e j).source)) ↔
    (∀ i, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) :=
  ⟨h.joint (u := u) hk,h.symm.joint (u := u) hk⟩

theorem regular {k : WithTop ℕ∞} (hk : k ≤ ∞) {f : M → F}
    (reg : ∀ j, ContDiffOn ℝ k (f ∘ c.e j) (c.e j).source) :
    ∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source := by
  apply regular_slice (u := fun _ : ℝ => f) _ (mem_univ (0 : ℝ))
  apply h.joint (u := fun _ : ℝ => f) hk
  intro j
  exact (reg j).comp contDiffOn_snd fun _ hz => hz.2

theorem regular_iff {k : WithTop ℕ∞} (hk : k ≤ ∞) (f : M → F) :
    (∀ j, ContDiffOn ℝ k (f ∘ c.e j) (c.e j).source) ↔
    (∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source) :=
  ⟨h.regular (f := f) hk,h.symm.regular (f := f) hk⟩

theorem test4_iff {φ : M → ℝ} : φ ∈ c.Test4 ↔ φ ∈ a.Test4 :=
  h.regular_iff (k := 4) (by simp) φ

theorem smoothScalar_iff {φ : M → ℝ} : c.SmoothScalar φ ↔ a.SmoothScalar φ :=
  h.regular_iff le_rfl φ

end Compatible

end Kahler.ComplexCover
