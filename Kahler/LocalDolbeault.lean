module

public import Kahler.ComplexCoordinates
import Kahler.ScalarHessian

/-! # From coordinate solvability to a local Dolbeault primitive

Correct one component at a time on shrinking open neighborhoods.
Closedness makes the residual holomorphic in all directions already
solved, so the next correction leaves those components unchanged.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian Filter
open scoped ContDiff Topology

/-- Local solvability in one variable, preserving holomorphic dependence
on a specified set of the other variables. -/
def PartialDbarSolver (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (U : Set (ι → ℂ)) (a : ι → ℂ) (g : (ι → ℂ) → ℂ) (i : ι) (S : Finset ι),
    IsOpen U → a ∈ U → ContDiffOn ℝ ∞ g U → i ∉ S →
    (∀ z ∈ U, ∀ j ∈ S, dbar (X j) (Y j) g z = 0) →
    ∃ (V : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      (∀ z ∈ V, dbar (X i) (Y i) f z = g z) ∧
      (∀ z ∈ V, ∀ j ∈ S, dbar (X j) (Y j) f z = 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

private theorem dbar_add (i : ι) {f g : W → ℂ} {z : W}
    (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) :
    dbar (X i) (Y i) (f + g) z = dbar (X i) (Y i) f z + dbar (X i) (Y i) g z := by
  rw [dbar_eq]
  exact ScalarHessian.dir_add _ _ _ df dg

namespace PartialDbarSolver
variable (solve : PartialDbarSolver ι) {U : Set (ι → ℂ)} {a : ι → ℂ}
include solve

/-- For a subsystem, smoothness and closedness need only hold on the
selected components. No equations are imposed on the remaining ones. -/
theorem primitive_on (op : IsOpen U) (ha : a ∈ U) (α : ι → W → ℂ) (S : Finset ι)
    (reg : ∀ j ∈ S, ContDiffOn ℝ ∞ (α j) U)
    (closed : ∀ z ∈ U, ∀ i ∈ S, ∀ j ∈ S,
      dbar (X i) (Y i) (α j) z = dbar (X j) (Y j) (α i) z) :
    ∃ (V : Set W) (f : W → ℂ), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ z ∈ V, ∀ i ∈ S, dbar (X i) (Y i) f z = α i z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨U,fun _ => 0,op,ha,Set.Subset.rfl,contDiffOn_const,by simp⟩
  | @insert i S hi ih =>
    have ins : S ⊆ insert i S := Finset.subset_insert _ _
    have mem := Finset.mem_insert_self i S
    obtain ⟨V,f,ov,av,sub,df,done⟩ := ih (fun j hj => reg j (ins hj))
      (fun z hz j hj k hk => closed z hz j (ins hj) k (ins hk))
    have dh : ContDiffOn ℝ ∞ (dbar (X i) (Y i) f) V := fun z hz =>
      (contDiff_dbar _ _ (df.contDiffAt (ov.mem_nhds hz)) (by simp)).contDiffWithinAt
    let g := α i - dbar (X i) (Y i) f
    have dg : ContDiffOn ℝ ∞ g V := ((reg i mem).mono sub).sub dh
    have compat (z : W) (hz : z ∈ V) (j : ι) (hj : j ∈ S) :
        dbar (X j) (Y j) g z = 0 := by
      have near := ov.mem_nhds hz
      have ej : dbar (X j) (Y j) f =ᶠ[𝓝 z] α j :=
        eventually_of_mem near fun y hy => done y hy j hj
      have h := dbar_add j ((dg.contDiffAt near).differentiableAt (by simp))
        ((dh.contDiffAt near).differentiableAt (by simp))
      rw [show g + dbar (X i) (Y i) f = α i from sub_add_cancel _ _,
        closed z (sub hz) j (ins hj) i mem, ← dbar_congr _ _ ej,
        dbar_dbar _ _ _ _ ((df.contDiffAt near).of_le (by simp))] at h
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    obtain ⟨T,u,ot,at',tv,du,di,zero⟩ := solve V a g i S ov av dg hi compat
    refine ⟨T,f+u,ot,at',tv.trans sub,(df.mono tv).add du,?_⟩
    intro z hz j hj
    rw [dbar_add _ ((df.contDiffAt (ov.mem_nhds (tv hz))).differentiableAt (by simp))
      ((du.contDiffAt (ot.mem_nhds hz)).differentiableAt (by simp))]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [di z hz]
      exact add_sub_cancel _ _
    · rw [zero z hz j hj, add_zero, done z (tv hz) j hj]

/-- The local ∂̄-Poincaré lemma for smooth closed (0,1)-forms. -/
theorem primitive (op : IsOpen U) (ha : a ∈ U) (α : ι → W → ℂ)
    (reg : ∀ j, ContDiffOn ℝ ∞ (α j) U)
    (closed : ∀ z ∈ U, ∀ i j, dbar (X i) (Y i) (α j) z = dbar (X j) (Y j) (α i) z) :
    ∃ (V : Set W) (f : W → ℂ), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ z ∈ V, ∀ i, dbar (X i) (Y i) f z = α i z := by
  obtain ⟨V,f,ov,av,sub,df,h⟩ := solve.primitive_on op ha α Finset.univ
    (fun j _ => reg j) (fun z hz i _ j _ => closed z hz i j)
  exact ⟨V,f,ov,av,sub,df,fun z hz i => h z hz i (Finset.mem_univ i)⟩

end PartialDbarSolver
end Kahler.ComplexCoordinates
