module

public import Kahler.CoverAutomorphism

/-! # Independence of holomorphic maps from compatible covers

The two covers may have different index types and need not be nested.
Only first derivatives of their mixed transitions are needed. The
identity component is formed in the compact-open topology on point
maps, so the induced identification preserves the action on the nose.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates
open scoped Topology HomeomorphTopology

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {c : ComplexCover ι J M}

structure Compatible (a : ComplexCover ι κ M) (c : ComplexCover ι J M) : Prop where
  forward : ∀ ⦃i j y⦄, y ∈ (a.e i).source → a.e i y ∈ (c.e j).target →
    DifferentiableAt ℂ ((c.e j).symm ∘ a.e i) y
  backward : ∀ ⦃j i z⦄, z ∈ (c.e j).source → c.e j z ∈ (a.e i).target →
    DifferentiableAt ℂ ((a.e i).symm ∘ c.e j) z

namespace Compatible
variable (h : a.Compatible c) {σ : M → M} {i l : κ} {j k : J} {y : ι → ℂ}

include h in
theorem symm : c.Compatible a := ⟨h.backward,h.forward⟩

/-- Write the map in any two charts through a pair of intermediate charts. -/
theorem germ (cont : Continuous σ) (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (c.e j).target) (hk : σ (a.e i y) ∈ (c.e k).target) :
    a.inCharts σ i l =ᶠ[𝓝 y]
      ((a.e l).symm ∘ c.e k) ∘ c.inCharts σ j k ∘ ((c.e j).symm ∘ a.e i) := by
  have d := (a.e i).continuousAt hi
  filter_upwards [d.eventually ((c.e j).open_target.mem_nhds hj),
    (cont.continuousAt.comp d).eventually ((c.e k).open_target.mem_nhds hk)] with z hs ht
  change σ (a.e i z) ∈ (c.e k).target at ht
  simp only [inCharts, Function.comp_apply, (c.e j).right_inv hs, (c.e k).right_inv ht]

private theorem step (hj : a.e i y ∈ (c.e j).target)
    (hk : σ (a.e i y) ∈ (c.e k).target) (hl : σ (a.e i y) ∈ (a.e l).target) :
    let z := (c.e j).symm (a.e i y)
    let w := c.inCharts σ j k z
    σ (c.e j z) ∈ (c.e k).target ∧ w ∈ (c.e k).source ∧ c.e k w ∈ (a.e l).target := by
  simp only [inCharts, Function.comp_apply, (c.e j).right_inv hj, (c.e k).right_inv hk]
  exact ⟨hk,(c.e k).map_target hk,hl⟩

include h

theorem differentiable (d : c.ComplexDifferentiable σ) : a.ComplexDifferentiable σ where
  continuous := d.continuous
  differentiable {i l y} hi hl := by
    obtain ⟨j,hj⟩ := c.covers (a.e i y)
    obtain ⟨k,hk⟩ := c.covers (σ (a.e i y))
    obtain ⟨p,q,s⟩ := step hj hk hl
    have m := d.differentiable ((c.e j).map_target hj) p
    exact ((h.backward q s).comp y (m.comp y (h.forward hi hj))).congr_of_eventuallyEq
      (germ d.continuous hi hj hk)

theorem complexDifferentiable_iff : c.ComplexDifferentiable σ ↔ a.ComplexDifferentiable σ :=
  ⟨h.differentiable,h.symm.differentiable⟩

theorem automorphisms_eq : c.automorphisms = a.automorphisms := by
  ext f
  exact h.complexDifferentiable_iff.and h.complexDifferentiable_iff

section Jacobian
variable [DecidableEq ι]

theorem unit (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (c.e j).target) :
    IsUnit (jac ((c.e j).symm ∘ a.e i) y).det := by
  have t : c.e j ((c.e j).symm (a.e i y)) ∈ (a.e i).target := by
    rw [(c.e j).right_inv hj]
    exact (a.e i).map_source hi
  apply jac_left_unit (h.backward ((c.e j).map_target hj) t) (h.forward hi hj)
  filter_upwards [(a.e i).open_source.mem_nhds hi,
    ((a.e i).continuousAt hi).eventually ((c.e j).open_target.mem_nhds hj)] with z hs ht
  simp only [Function.comp_apply, (c.e j).right_inv ht, (a.e i).left_inv hs, id_eq]

theorem holomorphic (d : c.MapsHolomorphically σ) : a.MapsHolomorphically σ where
  continuous := d.continuous
  smooth hi hl := (h.differentiable d.complexDifferentiable).smooth hi hl
  unit {i l y} hi hl := by
    obtain ⟨j,hj⟩ := c.covers (a.e i y)
    obtain ⟨k,hk⟩ := c.covers (σ (a.e i y))
    obtain ⟨p,q,s⟩ := step hj hk hl
    have m := d.complexDifferentiable.differentiable ((c.e j).map_target hj) p
    have u := h.forward hi hj
    rw [jac_congr (germ d.continuous hi hj hk),
      jac_comp (f := c.inCharts σ j k ∘ ((c.e j).symm ∘ a.e i)) (z := y)
        (h.backward q s) (m.comp y u),
      jac_comp (f := (c.e j).symm ∘ a.e i) (z := y) m u, det_mul, det_mul]
    exact ((h.unit hi hj).mul (d.unit ((c.e j).map_target hj) p)).mul (h.symm.unit q s)

theorem mapsHolomorphically_iff : c.MapsHolomorphically σ ↔ a.MapsHolomorphically σ :=
  ⟨h.holomorphic,h.symm.holomorphic⟩

end Jacobian

section Component
variable [CompactSpace M] [T2Space M]

omit h in
def componentCongr {H K : Subgroup (M ≃ₜ M)} (e : H = K) :
    ↥(Subgroup.connectedComponentOfOne ↥H) ≃* ↥(Subgroup.connectedComponentOfOne ↥K) :=
  e ▸ MulEquiv.refl _

omit h in
private theorem componentCongr_apply {H K : Subgroup (M ≃ₜ M)} (e : H = K)
    (g : Subgroup.connectedComponentOfOne ↥H) :
    (componentCongr e g).val.val = g.val.val := by
  subst K
  rfl

/-- Equality as subgroups of the same compact-open space identifies the
identity components without choosing paths or lifts. -/
def aut₀Equiv : a.Aut₀ ≃* c.Aut₀ := componentCongr h.automorphisms_eq.symm

@[simp] theorem aut₀Equiv_smul (g : a.Aut₀) (x : M) : h.aut₀Equiv g • x = g • x :=
  congrArg (fun u : M ≃ₜ M => u x) (componentCongr_apply h.automorphisms_eq.symm g)

@[simp] theorem aut₀Equiv_symm_smul (g : c.Aut₀) (x : M) :
    h.aut₀Equiv.symm g • x = g • x := by
  rw [← h.aut₀Equiv_smul, MulEquiv.apply_symm_apply]

theorem continuous_aut₀Equiv : Continuous h.aut₀Equiv := by
  apply c.aut₀_embedding.continuous_iff.mpr
  convert a.aut₀_embedding.continuous using 1
  funext g
  exact congrArg Homeomorph.toContinuousMap (componentCongr_apply h.automorphisms_eq.symm g)

theorem continuous_aut₀Equiv_symm : Continuous h.aut₀Equiv.symm := by
  apply a.aut₀_embedding.continuous_iff.mpr
  convert c.aut₀_embedding.continuous using 1
  funext g
  exact ContinuousMap.ext (h.aut₀Equiv_symm_smul g)

end Component
end Compatible
end Kahler.ComplexCover
