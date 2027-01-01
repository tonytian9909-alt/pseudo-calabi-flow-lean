module

public import Kahler.LinearizedEnergy
import Kahler.AutDifference

/-! # Variation of the integrated trace of a fixed Hermitian form

Along an affine path of metrics the derivative is the mixed second
intersection integral. Only the varying direction needs local primitives
to construct the path. Once the path is given, the tested form need only
be continuous.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set TimeIntegral MatrixCalculus MeasureTheory
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  {S T : a.Form} {u : ℝ → a.Potential} {I : Set ℝ}

/-- First variation at a single point. It depends only on the velocity
of the metric and the value of the fixed test form there. -/
theorem formTrace_density_deriv (T : a.Form) {r : ℝ} (x : M)
    (dg : HasDerivAt (fun s => (u s).metric (a.index x) (a.point x))
      (S.coeff (a.index x) (a.point x)) r) :
    HasDerivAt (fun s => Real.exp (b.ratio (u s) x) * (u s).formTrace T x)
      (Real.exp (b.ratio (u r) x) * ((u r).formTrace S x * (u r).formTrace T x -
        S.contraction T (u r) x)) r := by
  let i := a.index x
  let y := a.point x
  have slit : ((u r).metric i y).det ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (Complex.pos_iff.mp ((u r).metric_det_pos (a.point_mem x))).1)
  have de := ((real_log_det_deriv dg slit).sub_const (Complex.log (b.metric i y).det).re).exp
  have dt := relativeReal_deriv dg (hasDerivAt_const r (T.coeff i y))
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero slit))
  have d := de.mul dt
  rw [show relativeReal ((u r).metric i y) 0 = 0 from by simp [relativeReal],
    zero_sub, mul_assoc, mul_neg, ← sub_eq_add_neg, ← mul_sub] at d
  simp only [ratio, logDet, Complex.sub_re]
  exact d


section Path
variable (ho : IsOpen I)
  (hm : ∀ r ∈ I, ∀ i y, y ∈ (a.e i).source →
    (u r).metric i y = b.metric i y + r • S.coeff i y)
include ho hm

private theorem affine_metric_continuous {i : κ} {p : ℝ × (ι → ℂ)}
    (hp : p ∈ I ×ˢ (a.e i).source) :
    ContinuousAt (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2) p := by
  have mem := (a.e i).open_source.mem_nhds hp.2
  have g : ContinuousAt (b.metric i) p.2 := ((Form.metric b).cont i).continuousAt mem
  have s := (S.cont i).continuousAt mem
  refine ((g.comp (continuousAt_snd (p := p))).add
    (continuousAt_fst.smul (s.comp continuousAt_snd))).congr ?_
  filter_upwards [(ho.prod (a.e i).open_source).mem_nhds hp] with z hz
  exact (hm z.1 hz.1 i z.2 hz.2).symm

private theorem affine_inverse_continuous {i : κ} {p : ℝ × (ι → ℂ)}
    (hp : p ∈ I ×ˢ (a.e i).source) :
    ContinuousAt (fun z : ℝ × (ι → ℂ) => ((u z.1).metric i z.2)⁻¹) p := by
  refine (continuousAt_matrix_inv _ ?_).comp (b.affine_metric_continuous ho hm hp)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((u p.1).metric_det_pos hp.2).ne'

private theorem affine_exp_continuous :
    ContinuousOn (Function.uncurry fun s => fun x => Real.exp (b.ratio (u s) x)) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  let D := fun z : ℝ × (ι → ℂ) => ((u z.1).metric i z.2).det.re / (b.metric i z.2).det.re
  suffices h : ContinuousOn D (I ×ˢ (a.e i).source) from
    h.congr fun z hz => b.exp_ratio (u z.1) hz.2
  intro p hp
  have e : ContinuousAt (b.metric i) p.2 :=
    ((Form.metric b).cont i).continuousAt ((a.e i).open_source.mem_nhds hp.2)
  have d : Continuous (fun A : Matrix ι ι ℂ => A.det.re) := continuous_id.matrix_det.re
  exact ((d.continuousAt.comp (b.affine_metric_continuous ho hm hp)).div
    (d.continuousAt.comp (e.comp continuousAt_snd)) (b.density_pos i _ hp.2).ne').continuousWithinAt

private theorem affine_trace_continuous (T : a.Form) :
    ContinuousOn (Function.uncurry fun s => (u s).formTrace T) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  let tr := fun z : ℝ × (ι → ℂ) => relativeReal ((u z.1).metric i z.2) (T.coeff i z.2)
  suffices h : ContinuousOn tr (I ×ˢ (a.e i).source) from
    h.congr fun z hz => (u z.1).formTrace_chart T hz.2
  intro p hp
  have c := (T.cont i).continuousAt ((a.e i).open_source.mem_nhds hp.2)
  exact (continuousAt_trace_re ((b.affine_inverse_continuous ho hm hp).mul
    (c.comp continuousAt_snd))).continuousWithinAt

private theorem affine_contraction_continuous (T : a.Form) :
    ContinuousOn (Function.uncurry fun s => S.contraction T (u s)) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  let q := fun z : ℝ × (ι → ℂ) =>
    relativePair ((u z.1).metric i z.2) (S.coeff i z.2) (T.coeff i z.2)
  suffices h : ContinuousOn q (I ×ˢ (a.e i).source) from
    h.congr fun z hz => S.contraction_chart T (u z.1) hz.2
  intro p hp
  have c (V : a.Form) := ((V.cont i).continuousAt
    ((a.e i).open_source.mem_nhds hp.2)).comp (continuousAt_snd (p := p))
  have d := b.affine_inverse_continuous ho hm hp
  exact (continuousAt_trace_re (((d.mul (c S)).mul d).mul (c T))).continuousWithinAt

end Path

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The variation of the integrated trace along a two-sided affine path.
The two terms come respectively from the volume and the inverse metric. -/
theorem integral_formTrace_deriv (T : a.Form) (ho : IsOpen I) (h₀ : 0 ∈ I)
    (hu : u 0 = b) (hm : ∀ r ∈ I, ∀ i y, y ∈ (a.e i).source →
      (u r).metric i y = b.metric i y + r • S.coeff i y) :
    HasDerivAt (fun s => ∫ x, (u s).formTrace T x ∂(u s).volume ν)
      (∫ x, b.formTrace S x * b.formTrace T x - S.contraction T b x ∂b.volume ν) 0 := by
  let := b.volume_finite ν
  let f (s : ℝ) (x : M) := Real.exp (b.ratio (u s) x) * (u s).formTrace T x
  let g (s : ℝ) (x : M) := Real.exp (b.ratio (u s) x) *
    ((u s).formTrace S x * (u s).formTrace T x - S.contraction T (u s) x)
  have e := b.affine_exp_continuous ho hm
  have t := b.affine_trace_continuous ho hm T
  have cf : ContinuousOn (Function.uncurry f) (I ×ˢ univ) := e.mul t
  have cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ) :=
    e.mul (((b.affine_trace_continuous ho hm S).mul t).sub (b.affine_contraction_continuous ho hm T))
  have d (r : ℝ) (hr : r ∈ interior I) (x : M) : HasDerivAt (fun s => f s x) (g r x) r := by
    let i := a.index x
    let y := a.point x
    have dd : HasDerivAt (fun s : ℝ => b.metric i y + s • S.coeff i y) (S.coeff i y) r := by
      simpa only [one_smul] using!
        ((hasDerivAt_id' r).smul_const (S.coeff i y)).const_add (b.metric i y)
    refine b.formTrace_density_deriv (u := u) (S := S) T x (dd.congr_of_eventuallyEq ?_)
    filter_upwards [mem_interior_iff_mem_nhds.mp hr] with s hs using hm s hs i y (a.point_mem x)
  have deriv := integral_deriv (ν := b.volume ν) cf
    (cg.mono (prod_mono interior_subset Subset.rfl)) d (ho.interior_eq.symm ▸ h₀)
  have eq (s : ℝ) : (∫ x, (u s).formTrace T x ∂(u s).volume ν) = ∫ x, f s x ∂b.volume ν := by
    rw [b.volume_ratio ν (u s), integral_exp_density (b.continuous_ratio _)]
  simp_rw [eq]
  simpa only [g,hu,ratio,sub_self,Complex.zero_re,Real.exp_zero,one_mul] using deriv

/-- If a form pairs trivially with every Kähler metric, it also pairs
trivially to second order with every locally Hessian direction. -/
theorem integral_mixed_trace_zero (hS : S.LocallyHessian)
    (hall : ∀ k : a.Potential, (∫ x, k.formTrace T x ∂k.volume ν) = 0) :
    (∫ x, b.formTrace S x * b.formTrace T x - S.contraction T b x ∂b.volume ν) = 0 := by
  obtain ⟨I,ho,h₀,u,hu,hm⟩ := b.form_path hS
  exact (b.integral_formTrace_deriv ν T ho h₀ hu hm).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall fun s => hall (u s)))

theorem integral_trace_sq_sub_contraction_zero (hT : T.LocallyHessian)
    (hall : ∀ k : a.Potential, (∫ x, k.formTrace T x ∂k.volume ν) = 0) :
    (∫ x, (b.formTrace T x)^2 - T.contraction T b x ∂b.volume ν) = 0 := by
  simpa only [sq] using b.integral_mixed_trace_zero ν hT hall


end Kahler.ComplexCover.Potential
