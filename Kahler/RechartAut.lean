module

public import Kahler.CoverCompatibility
public import Kahler.Rechart

/-! # Holomorphic maps on a refined cover

The refinement may discard or duplicate charts. Each mixed transition is a
composition of one original transition with one biholomorphic coordinate change.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) {σ : M → M}

theorem compatible : a.Compatible r.atlas where
  forward {i j y} hi hj := by
    have d := a.transition i (r.old j) y hi hj
    exact ((r.inv j).differentiable (by simp) _).comp y (d.differentiableAt (by simp))
  backward {j i z} hj hi := by
    have d := a.transition (r.old j) i (r.change j z) (r.mem hj) hi
    exact (d.differentiableAt (by simp)).comp z ((r.hol j).differentiable (by simp) z)

theorem complexDifferentiable_iff :
    r.atlas.ComplexDifferentiable σ ↔ a.ComplexDifferentiable σ :=
  r.compatible.complexDifferentiable_iff

theorem mapsHolomorphically_iff [DecidableEq ι] :
    r.atlas.MapsHolomorphically σ ↔ a.MapsHolomorphically σ :=
  r.compatible.mapsHolomorphically_iff

theorem automorphisms_eq : r.atlas.automorphisms = a.automorphisms :=
  r.compatible.automorphisms_eq

variable [CompactSpace M] [T2Space M]

def aut₀Equiv : a.Aut₀ ≃* r.atlas.Aut₀ := r.compatible.aut₀Equiv

@[simp] theorem aut₀Equiv_smul (g : a.Aut₀) (x : M) : r.aut₀Equiv g • x = g • x :=
  r.compatible.aut₀Equiv_smul g x

@[simp] theorem aut₀Equiv_symm_smul (g : r.atlas.Aut₀) (x : M) :
    r.aut₀Equiv.symm g • x = g • x :=
  r.compatible.aut₀Equiv_symm_smul g x

theorem continuous_aut₀Equiv : Continuous r.aut₀Equiv := r.compatible.continuous_aut₀Equiv

theorem continuous_aut₀Equiv_symm : Continuous r.aut₀Equiv.symm :=
  r.compatible.continuous_aut₀Equiv_symm

end Kahler.ComplexCover.Rechart
