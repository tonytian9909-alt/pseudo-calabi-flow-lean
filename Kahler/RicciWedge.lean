module

public import Kahler.HermitianWedgeTrace
public import Kahler.FormEnergy
public import Kahler.ChartWedgeMeasure
import Kahler.CompactRicci
import Mathlib.Tactic.Positivity

/-! # Scalar curvature via the Ricci form and top powers

The logarithm is taken on the full coordinate density of ωⁿ. Its
constant n! 2ⁿ disappears under ∂∂̄. The mixed product permits an
indefinite Ricci form. A potential unit d contributes a factor 1/d
to Ricci, whereas the dimension factor multiplies the wedge ratio.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian MatrixCalculus Filter
open scoped Topology ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor n! 2ⁿ in the chart density is constant on the whole germ. -/
theorem gram_log_topWedgeDensity {T : (ι → ℂ) → Matrix ι ι ℂ} {y : ι → ℂ}
    (pos : ∀ᶠ z in 𝓝 y, (T z).PosDef) :
    gram X Y (fun z => (Real.log (topWedgeDensity (T z)) : ℂ)) y =
      gram X Y (logDet T) y := by
  let c := ((Fintype.card ι).factorial : ℝ) * 2 ^ Fintype.card ι
  have hc : 0 < c := by unfold c; positivity
  apply gram_congr_const X Y (c := (Real.log c : ℂ))
  filter_upwards [pos] with z hz
  have det := Complex.pos_iff.mp hz.det_pos
  have log : logDet T z = (Real.log (T z).det.re : ℂ) := by
    rw [logDet, Complex.ofReal_log det.1.le]
    exact congrArg Complex.log (Complex.ext rfl det.2.symm)
  rw [log, topWedgeDensity_eq hz.posSemidef, mul_comm, Real.log_mul det.1.ne' hc.ne',
    Complex.ofReal_add]

namespace ComplexCover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {b u : a.Potential} {f : M → ℝ}

theorem Potential.ricci_of_topWedgeDensity (u : a.Potential)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    -gram X Y (fun z => (Real.log (topWedgeDensity (u.metric i z)) : ℂ)) y =
      u.chartRicci i y := by
  apply congrArg Neg.neg
  exact gram_log_topWedgeDensity
    (((a.e i).open_source.eventually_mem hy).mono fun z hz => u.positive i z hz)

/-- n Ric(ω) ∧ ωⁿ⁻¹ / ωⁿ with ddᶜ = i∂∂̄/d. The argument f is the
perturbation in geometric units, before multiplying the potential by d. -/
def Form.wedgeScalar (G : a.Form) (d : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  let i := a.index x
  let y := a.point x
  let T := a.testForm G.coeff f i
  let R := -gram X Y (fun z => (Real.log (topWedgeDensity (T z)) : ℂ)) y
  (Fintype.card ι : ℝ) * mixedWedgeRatio (Fintype.equivFin ι) (T y) R / d

theorem Potential.Represents.wedgeScalar_eq (p : b.Represents u f) (d : ℝ) (x : M) :
    (Form.metric b).wedgeScalar d f x = (Form.metric b).scalarAt f x / d := by
  let i := a.index x
  let y := a.point x
  have hy : y ∈ (a.e i).source := a.point_mem x
  have eq : a.testForm (Form.metric b).coeff f i =ᶠ[𝓝 y] u.metric i := by
    filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
    simp only [Form.metric, testForm, p.gram hz, add_sub_cancel]
  have ric := gram_congr X Y (x := y) (u := fun z =>
      (Real.log (topWedgeDensity (a.testForm (Form.metric b).coeff f i z)) : ℂ))
    (v := fun z => (Real.log (topWedgeDensity (u.metric i z)) : ℂ))
    (eq.mono fun _ hz => congrArg (fun A => (Real.log (topWedgeDensity A) : ℂ)) hz)
  have h : (u.metric i y).PosDef := u.positive i y hy
  have trace := u.traceRicci_chart u hy
  rw [show a.e i y = x from a.point_eq x] at trace
  unfold Form.wedgeScalar
  dsimp only
  rw [ric, u.ricci_of_topWedgeDensity hy, eq.self_of_nhds,
    mixedWedgeRatio_eq_trace_of_hermitian (Fintype.equivFin ι) h (u.chartRicci_hermitian hy),
    ← trace]
  exact congrArg (· / d) (p.scalarOf_testForm x).symm

end ComplexCover
end Kahler
