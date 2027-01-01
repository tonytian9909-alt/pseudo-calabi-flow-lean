module

public import Kahler.Dbar.DolbeaultFlux
public import Kahler.FormTraceRegular
import Mathlib.Tactic.NormNum

/-! # Stokes for real parts of local potentials with holomorphic jumps

The real trace of the complex Hessian sees only the real part.
The cutoff derivatives use the full complex potential.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form.DolbeaultPrimitive
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus ScalarHessian MeasureTheory
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder ComplexConjugate Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {T : a.Form} (p : T.DolbeaultPrimitive) (b : a.Potential)
  {i j : κ} {y : ι → ℂ} {u : M → ℝ}

theorem cofactor_trace (hi : y ∈ (a.e i).source) :
    (cofactor (b.metric i) y * gram X Y (p.f i) y).trace.re =
      (b.metric i y).det.re * b.formTrace T (a.e i y) := by
  have e : (b.metric i y).det = ((b.metric i y).det.re : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.mp (b.metric_det_pos hi)).2.symm
  rw [b.formTrace_chart T hi,← p.trace_eq b hi,cofactor,e,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Complex.re_ofReal_mul,relativeReal,Complex.ofReal_re]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def fluxChart (i : κ) :
    OpenFluxChart (b.volume ν) ν (fun _ => 0) (b.formTrace T) (fun _ => 0)
      (w.w i) (p.action b (w.w i)) (RealFlux.dirs X Y) := by
  let c := (b.represents_self.atlas w ν).chart i
  refine OpenFluxChart.of_hessian (f := p.f i) c.isOpen c.region c.param c.cont
    c.density c.measurable (fun y hy => (c.positive y hy).le) c.volume ?_
    c.cutoff c.compact c.interior contDiffOn_const (c.densityOn .ordinary)
    ((p.smooth i).of_le (by norm_num)) (contDiffOn_const (c := (1:ℝ))) ?_ ?_ ?_
  · intro x hx
    obtain ⟨γ,hγ,hc,hd⟩ := p.curve b w x
    have out : x ∉ tsupport (w.w i) := mt (@w.support i x) hx
    exact ⟨c.outside x hx,Cutoff.derivative_zero (hγ.symm ▸ out) hc (hd i)⟩
  · intro y hy
    rw [one_mul]
    have z : RealFlux.pair X Y (cofactor (b.metric i)) (p.f i) (fun _ => 1) y = 0 := by
      simp [RealFlux.pair,dz]
    exact (congrArg (_ + ·) z).trans ((add_zero _).trans (p.cofactor_trace b hy))
  · intro y hy
    simp [RealFlux.pair,dz]
  · intro y hy
    rw [one_mul]
    exact p.cofactor_action b (w.cutoff i) hy

include p w in
theorem integral_trace :
    (∫ x, b.formTrace T x ∂b.volume ν) = 0 := by
  let := b.volume_finite ν
  apply Green.integral_eq_zero (u := fun _ => 0) (pair := fun _ => 0)
  refine Green.of_open_charts (fun i => p.fluxChart b w ν i)
    continuous_const (b.continuous_formTrace T) continuous_const w.continuous
    (fun i => p.continuous_action b (w.cutoff i)) w.one ?_
  intro x
  obtain ⟨γ,hγ,_,d⟩ := p.curve b w x
  exact ⟨γ,hγ,d⟩

end Kahler.ComplexCover.Form.DolbeaultPrimitive
