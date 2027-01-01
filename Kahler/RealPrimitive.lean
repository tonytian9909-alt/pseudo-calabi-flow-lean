module

public import Kahler.LocalDolbeault
public import Kahler.PotentialCharts
import Kahler.GramLinear

/-! # A real potential from a local Dolbeault primitive

Taking twice the real part adds the adjoint of the mixed Hessian.
Thus the complex primitive only has to recover one summand of the
prescribed Hermitian matrix.
-/
@[expose] public section
namespace Kahler
open ComplexHessian Filter Matrix Set
open PotentialChart (complexify)
open scoped ContDiff Topology ComplexConjugate

namespace ComplexHessian
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : ι → E) {u : E → ℂ} {x : E}

theorem gram_conj (hu : ContDiffAt ℝ 2 u x) :
    gram X Y (fun z => conj (u z)) x = (gram X Y u x)ᴴ := by
  have hc : ContDiffAt ℝ 2 (fun z => conj (u z)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x hu
  exact Matrix.ext fun i j =>
    (conj_dz_dbar (X j) (Y j) (X i) (Y i) hu hc EventuallyEq.rfl).symm

theorem gram_twice_re (hu : ContDiffAt ℝ 2 u x) :
    gram X Y (complexify (fun z => 2 * (u z).re)) x =
      gram X Y u x + (gram X Y u x)ᴴ := by
  have e : complexify (fun z => 2 * (u z).re) = u + fun z => conj (u z) := by
    funext z
    simp only [complexify, Pi.add_apply, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [e, gram_add X Y (g := fun z => conj (u z)) hu
    (Complex.conjCLE.contDiff.contDiffAt.comp x hu), gram_conj X Y hu]

end ComplexHessian

namespace ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

/-- Local real potential for the Hermitian symmetrization of ∂α, with
α a smooth ∂̄-closed (0,1)-form. No positivity of T is needed. -/
theorem PartialDbarSolver.real_primitive (solve : PartialDbarSolver ι)
    {U : Set W} {a : W} {T : W → Matrix ι ι ℂ}
    (op : IsOpen U) (ha : a ∈ U) (α : ι → W → ℂ)
    (reg : ∀ j, ContDiffOn ℝ ∞ (α j) U)
    (closed : ∀ z ∈ U, ∀ i j, dbar (X i) (Y i) (α j) z = dbar (X j) (Y j) (α i) z)
    (eq : ∀ z ∈ U, ∀ i j,
      dz (X i) (Y i) (α j) z + conj (dz (X j) (Y j) (α i) z) = T z i j) :
    ∃ (V : Set W) (f : W → ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      EqOn (gram X Y (complexify f)) T V := by
  obtain ⟨V,u,ov,av,sub,du,sol⟩ := solve.primitive op ha α reg closed
  refine ⟨V,fun z => 2 * (u z).re,ov,av,sub,
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn du),?_⟩
  intro z hz
  have mixed (i j : ι) : gram X Y u z i j = dz (X i) (Y i) (α j) z :=
    dz_congr _ _ (eventually_of_mem (ov.mem_nhds hz) fun y hy => sol y hy j)
  rw [gram_twice_re X Y ((du.contDiffAt (ov.mem_nhds hz)).of_le (by simp))]
  ext i j : 1
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, mixed, mixed]
  exact eq z (sub hz) i j

end ComplexCoordinates
end Kahler
