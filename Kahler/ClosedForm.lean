module

public import Kahler.LocalDDbar
public import Kahler.FundamentalDerivative

/-! # Closedness of the fundamental form and local Kähler potentials

The exterior derivative is the real differential of the ordinary
alternating two-form. Hermitian symmetry relates its two complex types.
The local equivalence does not require a finite cover or a metric on
the underlying topological space.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates Set
open PotentialChart (complexify)
open scoped ContDiff Topology Matrix.Norms.Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

namespace ComplexCoordinates

theorem closed_iff_rowClosed {T : W → Matrix ι ι ℂ} {z : W}
    (reg : DifferentiableAt ℝ T z) (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian) :
    extDeriv (fundamental ∘ T) z = 0 ↔ RowClosed T z := by
  rw [extDeriv_fundamental_eq_zero_iff reg herm]
  exact ⟨dz_symm_of_cyclic,cyclic_of_dz_symm herm⟩

theorem local_potential_of_closed {T : W → Matrix ι ι ℂ} {U : Set W} {a : W}
    (op : IsOpen U) (ha : a ∈ U) (reg : ContDiffOn ℝ ∞ T U)
    (herm : ∀ z ∈ U, (T z).IsHermitian)
    (closed : ∀ z ∈ U, extDeriv (fundamental ∘ T) z = 0) :
    ∃ (V : Set W) (f : W → ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      EqOn (ComplexHessian.gram X Y (complexify f)) T V := by
  apply exists_local_ddbar op ha reg herm
  intro z hz
  exact (closed_iff_rowClosed ((reg.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
    ((op.eventually_mem hz).mono herm)).mp (closed z hz)

end ComplexCoordinates

namespace ComplexCover.Form
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} {G : a.Form}

/-- The input is a tensor field. Neither local primitives nor a
choice of refinements occurs in the closedness condition. -/
structure IsKahler (G : a.Form) : Prop where
  positive : ∀ i y, y ∈ (a.e i).source → (G.coeff i y).PosDef
  smooth : ∀ i, ContDiffOn ℝ ∞ (G.coeff i) (a.e i).source
  closed : ∀ i y, y ∈ (a.e i).source → extDeriv (fundamental ∘ G.coeff i) y = 0

theorem IsKahler.locallyKahler (h : G.IsKahler) : G.LocallyKahler where
  positive := h.positive
  primitive i _ hy := local_potential_of_closed (a.e i).open_source hy
    (h.smooth i) (G.herm i) (h.closed i)

theorem LocallyKahler.isKahler (h : G.LocallyKahler) : G.IsKahler where
  positive := h.positive
  smooth := h.primitive.smooth
  closed i y hy := by
    have op := (a.e i).open_source
    have reg := (h.primitive.smooth i).contDiffAt (op.mem_nhds hy)
    exact (closed_iff_rowClosed (reg.differentiableAt (by simp))
      ((op.eventually_mem hy).mono (G.herm i))).mpr (h.primitive.rowClosed i y hy)

theorem isKahler_iff_locallyKahler : G.IsKahler ↔ G.LocallyKahler :=
  ⟨IsKahler.locallyKahler,LocallyKahler.isKahler⟩

end ComplexCover.Form
end Kahler
