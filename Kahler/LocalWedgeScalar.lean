module

public import Kahler.RicciWedge
public import Kahler.LocalSmoothPath
public import Kahler.LocalPerturbedScalar
import Mathlib.Tactic.Ring

/-! # Wedge and trace scalar expressions on the original cover

The real alternating form associated to a matrix and the real part of
its relative trace both depend only on its Hermitian part. This lets us
compare the two pointwise expressions before assuming regularity of the
background. On a locally Kähler background they give the same curvature
as on the finite atlas of local potentials.
-/
@[expose] public section
namespace Kahler
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter
open scoped Topology ComplexOrder ComplexConjugate

variable {ι : Type*} [Fintype ι]

namespace ComplexCoordinates

theorem fundamental_conjTranspose (A : Matrix ι ι ℂ) :
    fundamental Aᴴ = fundamental A := by
  have pair (v w : ι → ℂ) : v ⬝ᵥ Aᴴ *ᵥ star w = conj (w ⬝ᵥ A *ᵥ star v) := by
    rw [dotProduct_mulVec,dotProduct_star,star_vecMul,conjTranspose_conjTranspose,Complex.star_def]
  ext v
  rw [fundamental_eval,fundamental_eval,pair,pair,Complex.conj_im,Complex.conj_im]
  ring

/-- The real mixed ratio discards the skew-Hermitian part of the direction. -/
theorem mixedWedgeRatio_eq_real_trace [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    {B : Matrix ι ι ℂ} (hb : B.PosDef) (A : Matrix ι ι ℂ) :
    (n : ℝ) * mixedWedgeRatio e B A = (B⁻¹ * A).trace.re := by
  let P := (2 : ℝ)⁻¹ • (A + Aᴴ)
  have herm : P.IsHermitian :=
    (isHermitian_add_transpose_self A).smul (star_trivial _)
  have eq : fundamental P = fundamental A := by
    unfold P
    rw [← fundamentalCLM_apply, map_smul, map_add, fundamentalCLM_apply,
      fundamentalCLM_apply, fundamental_conjTranspose, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  have tr : (B⁻¹ * Aᴴ).trace = conj (B⁻¹ * A).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hb.isHermitian.inv.eq,
      trace_mul_comm]
  have trace := mixedWedgeRatio_eq_trace_of_hermitian e hb herm
  unfold mixedWedgeRatio fundamentalExterior at trace ⊢
  rw [eq] at trace
  unfold P at trace
  rw [Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, tr, Complex.smul_re,
    smul_eq_mul, Complex.add_re, Complex.conj_re] at trace
  rw [trace]
  ring

end ComplexCoordinates

variable [DecidableEq ι]

namespace ComplexCover.Form

variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {G : a.Form} {f : M → ℝ}

theorem wedgeScalar_eq_of_positive (hf : G.positivePerturbation f) (d : ℝ) (x : M) :
    G.wedgeScalar d f x = G.scalarAt f x / d := by
  have pos : ∀ᶠ z in 𝓝 (a.point x), (a.testForm G.coeff f (a.index x) z).PosDef :=
    ((a.e (a.index x)).open_source.eventually_mem (a.point_mem x)).mono (hf _)
  simp only [wedgeScalar,scalarAt,scalarOf,gram_log_topWedgeDensity pos,
    mixedWedgeRatio_eq_real_trace _ pos.self_of_nhds]

theorem wedgeScalar_eq (hf : G.smoothPotential 1 f) (d : ℝ) (x : M) :
    G.wedgeScalar d f x = G.scalarAt f x / d :=
  wedgeScalar_eq_of_positive
    (by simpa only [inv_one,one_smul] using (smoothPotential_charts_iff.mp hf).2) d x

theorem LocallyKahler.wedgeScalar_eq [CompactSpace M] (h : G.LocallyKahler)
    (hf : G.smoothPotential 1 f) (d : ℝ) :
    (Form.metric h.potential).wedgeScalar d f = G.wedgeScalar d f := by
  funext x
  rw [Form.wedgeScalar_eq (h.smoothPotential_iff.mpr hf), Form.wedgeScalar_eq hf,
    h.scalarAt_eq hf]

end ComplexCover.Form
end Kahler
