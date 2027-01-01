module

public import Kahler.HermitianWedgeTrace
import Mathlib.Tactic.Positivity

/-! # One moving factor in a top exterior power

Compute the coefficient of the actual exterior product relative to
the top power of a positive background. Use the signed Hermitian trace
formula for a semipositive direction.
All derivatives are pointwise, before integration.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates MeasureTheory Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

namespace ComplexCoordinates

variable [DecidableEq ι] {B A : Matrix ι ι ℂ}

theorem mixedWedgeRatio_eq_deriv {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)
    (hb : B.PosDef) (ha : A.PosSemidef) :
    mixedWedgeRatio e B A = deriv (fun t : ℝ => (B + t • A).det.re / B.det.re) 0 / n := by
  rw [eq_div_iff (by positivity : (n : ℝ) ≠ 0), mul_comm,
    mixedWedgeRatio_eq_trace_of_hermitian e hb ha.isHermitian,
    ((MatrixCalculus.det_pencil_deriv B A hb.det_pos).div_const _).deriv,
    mul_div_cancel_left₀ _ (Complex.pos_iff.mp hb.det_pos).1.ne']

end ComplexCoordinates

namespace ComplexCover.Potential
section Topological
variable {κ X : Type*} [DecidableEq ι] [TopologicalSpace X] {a : ComplexCover ι κ X}
  (b u : a.Potential)

theorem mixedWedgeRatio_eq (hn : 0 < Fintype.card ι) (x : X) :
    mixedWedgeRatio (Fintype.equivFin ι) (b.metric (a.index x) (a.point x))
      (u.metric (a.index x) (a.point x)) = b.mixedCoefficient u 1 x := by
  rw [mixedWedgeRatio_eq_deriv _ hn]
  · simp only [mixedCoefficient, detRatio, Complex.ofReal_one, one_smul]
  · exact b.positive _ _ (a.point_mem x)
  · exact (u.positive _ _ (a.point_mem x)).posSemidef

variable [Fintype κ] [MeasurableSpace X]

/-- The intersection ∫ ω_u ∧ ω_b^(n−1) in top wedge units. -/
def mixedWedgeIntegral (b u : a.Potential) : ℝ :=
  ∫ x, mixedWedgeRatio (Fintype.equivFin ι) (b.metric (a.index x) (a.point x))
    (u.metric (a.index x) (a.point x)) ∂a.wedgeMeasure b.metric univ

end Topological

variable {κ X : Type*} [DecidableEq ι] [Fintype κ] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X} (b u : a.Potential)

theorem mixedWedgeIntegral_eq
    (hn : 0 < Fintype.card ι) :
    b.mixedWedgeIntegral u = b.mixedIntegral u 1 := by
  rw [mixedWedgeIntegral, b.wedgeMeasure_eq_topPower]
  simp_rw [b.mixedWedgeRatio_eq u hn]
  rfl

end ComplexCover.Potential
end Kahler
