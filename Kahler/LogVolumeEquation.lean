module

public import Kahler.RelativeDensity
public import Kahler.Parabolic.LogDetSecant

/-! # A positive Monge–Ampère equation in logarithmic coordinates

The determinant quotient is real and positive on every chart. This
identification needs only two derivatives of the perturbation.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {φ F : M → ℝ}

theorem log_det_ratio_eq (reg : a.Twice φ)
    (pos : ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian φ i y).PosDef)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    Real.log ((b.metric i y + a.hessian φ i y).det.re / (b.metric i y).det.re) =
      b.relativeDensity φ (a.e i y) := by
  have ht := pos _ _ hy
  have hb : (b.metric i y).PosDef := b.positive _ _ hy
  rw [Real.log_div (Complex.pos_iff.mp ht.det_pos).1.ne'
    (Complex.pos_iff.mp hb.det_pos).1.ne', b.relativeDensity_eq reg pos hy,
    log_det_re ht, log_det_re hb]

/-- Equality as a global function can be tested in every chart. -/
theorem relativeDensity_eq_iff_log (reg : a.Twice φ)
    (pos : ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian φ i y).PosDef) :
    b.relativeDensity φ = F ↔ ∀ i y, y ∈ (a.e i).source →
      Real.log ((b.metric i y + a.hessian φ i y).det.re / (b.metric i y).det.re) = F (a.e i y) := by
  constructor
  · intro eq i y hy
    rw [b.log_det_ratio_eq reg pos hy, eq]
  · intro eq
    funext x
    have h := eq _ _ (a.point_mem x)
    rwa [b.log_det_ratio_eq reg pos (a.point_mem x), a.point_eq] at h

end Kahler.ComplexCover.Potential
