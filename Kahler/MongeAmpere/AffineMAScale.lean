module

public import Kahler.MongeAmpere.AffineMA
public import Kahler.MongeAmpere.MongeAmpereScale

/-! # Positive rescaling of the affine Monge–Ampère equation

The source and slope transform inversely. No volume normalization is
needed because both determinants in the log ratio acquire the same factor.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b k : a.Potential}

theorem ratio_scale_metric {v u : a.Potential} {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y)
    (move : ∀ i y, y ∈ (a.e i).source → u.metric i y = (c : ℂ) • v.metric i y) (x : M) :
    k.ratio u x = b.ratio v x := by
  apply Real.exp_injective
  have h := a.point_mem x
  rw [← a.point_eq x, k.exp_ratio u h, b.exp_ratio v h, move _ _ h, eq _ _ h,
    Matrix.det_smul, Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]

/-- Solve with datum f/c and slope βc on b, then multiply the solution
by c to recover datum f and slope β on k. -/
theorem AffineMA.scale (solve : b.AffineMA) {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.AffineMA := by
  intro f hf β hβ
  obtain ⟨v,ψ,hψ,rep,sol⟩ := solve (fun x => c⁻¹ * f x)
    (fun i => contDiffOn_const.mul (hf i)) (β*c) (mul_pos hβ hc)
  obtain ⟨u,hu,move⟩ := rep.scale_metric hc eq
  refine ⟨u,fun x => c * ψ x,fun i => contDiffOn_const.mul (hψ i),hu,?_⟩
  intro x
  rw [ratio_scale_metric hc eq move x, sol x, mul_assoc, mul_sub c,
    mul_inv_cancel_left₀ hc.ne']

end Kahler.ComplexCover.Potential
