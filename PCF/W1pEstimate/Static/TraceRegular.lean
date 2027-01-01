module

public import Kahler.AtlasScalar
public import PCF.W1pEstimate.Static.TraceCharts
import Mathlib.Tactic.Ring

/-! # All scalar regularity for the inverse trace test

The three chart tests already contain the required changes of frame.
Use the same mixed cofactor on the exponential twice to recover the
gradient term A with two powers of the weight. This also separates the
Hessian term from the sum in the Green identity.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open Kahler ScalarHessian MatrixCalculus MeasureTheory
open scoped ComplexConjugate Topology Matrix.Norms.Operator RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair (Fin n) E) (p l : ℝ)

theorem real_weight : ∀ᶠ z in 𝓝 s.x, conj (Complex.exp (exponent s p l z)) =
    Complex.exp (exponent s p l z) := by
  filter_upwards [real_exponent s p l] with z hz
  rw [← Complex.exp_conj, hz]

theorem flux_exp_self :
    let W := fun y => Complex.exp (exponent s p l y)
    RealFlux.Contractions s.X s.Y (mixedCofactor s.g s.g₀) W W s.x s.density
      (weightAt s p l * ((frame s p l).wedgeH p l + (frame s p l).A))
      (weightAt s p l ^ 2 * (frame s p l).A) := by
  intro W
  have he := (smooth_exponent s p l).differentiableAt (by norm_num)
  refine ⟨(flux_exp s p l).hessian, ?_⟩
  have h := (s.mixed_contractions W he.cexp (real_weight s p l)).along
  refine h.trans (congrArg (s.density * ·) ?_)
  change Wedge.pair s.w (grad s.X s.Y W s.x) (grad s.X s.Y W s.x) =
    weightAt s p l ^ 2 * Wedge.pair s.w (grad s.X s.Y (exponent s p l) s.x)
      (grad s.X s.Y (exponent s p l) s.x)
  rw [weightAt, ← exponent_value]
  simp only [W, Wedge.pair, Wedge.metric, grad_exp s.X s.Y he (real_exponent s p l),
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace ChartTests
variable {M V κ : Type*} [MeasurableSpace M] [MetricSpace M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [Fintype κ]
  {μ : Measure M} {ν : Measure V} {r : M → NormalPair (Fin n) E}
  {a : PotentialAtlas κ μ ν r} {p l : ℝ}

/-- Supply just the three scalars. The cutoff derivatives are obtained
from one common family of point charts. -/
theorem of_scalars {q : M → E → M} (cut : a.Cutoffs q)
    (u : a.Scalar (observable r p l) (fun x => weighted (r x) p l))
    (F : a.Scalar (fun x => ((r x).F (r x).x).re) (fun x => (r x).F))
    (W : a.Scalar (fun x => weightAt (r x) p l)
      (fun x z => Complex.exp (exponent (r x) p l z))) :
    ChartTests a p l :=
  ⟨u.test u cut _, F.test u cut _, W.test u cut _⟩

/-- Division is only by the exponential weight, so the argument also
works in dimension one where the mixed cofactor vanishes. -/
theorem regular (t : ChartTests a p l)
    (sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U) :
    FrameContinuity p l (fun x => weightAt (r x) p l) (fun x => traceAt (r x))
      (fun x => frame (r x) p l) := by
  let W := fun x => weightAt (r x) p l
  have hw (x) : W x ≠ 0 := (Real.exp_pos _).ne'
  have cw : Continuous W := a.continuous_of_sections sections
    fun i => (t.exp.smooth i).continuousOn
  have ct : Continuous fun x => traceAt (r x) :=
    a.continuous_of_sections sections fun i => (a.chart i).continuousOn_traces.1
  have c₂ : Continuous fun x => ∑ i, (r x).w i ^ 2 :=
    a.continuous_of_sections sections fun i => (a.chart i).continuousOn_traces.2
  have cd : Continuous fun x => (frame (r x) p l).D := by
    refine ((ct.pow 2).sub c₂).congr fun x => ?_
    change traceAt (r x) ^ 2 - ∑ i, (r x).w i ^ 2 = Wedge.remainder (r x).w
    rw [Wedge.remainder_eq, traceAt, (r x).value, Complex.ofReal_re]
  have obs (i : κ) := (t.u.smooth i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨cl, cx⟩ := t.u.continuous_contractions sections obs fun x => flux_u (r x) p l
  obtain ⟨cf, cj⟩ := t.F.continuous_contractions sections obs fun x => flux_F (r x) p l
  obtain ⟨ch, cz⟩ := t.exp.continuous_contractions sections obs fun x => flux_exp (r x) p l
  have h := t.exp.self (fun x => (smooth_exponent (r x) p l).cexp.differentiableAt (by norm_num))
    (fun x => real_weight (r x) p l)
  have cA' := (h.continuous_contractions sections (fun i => (h.smooth i).of_le (by norm_num))
    (fun x => flux_exp_self (r x) p l)).2
  have ca : Continuous fun x => (frame (r x) p l).A :=
    (cA'.div (cw.pow 2) (fun x => pow_ne_zero _ (hw x))).congr
      fun x => mul_div_cancel_left₀ _ (pow_ne_zero _ (hw x))
  exact ⟨cw, ct, cx, cj, ca, (cz.div cw hw).congr fun x => mul_div_cancel_left₀ _ (hw x),
    cd, cl, cf, ((ch.div cw hw).sub ca).congr fun x => by
      dsimp only [Pi.sub_apply, Pi.div_apply, W]
      rw [mul_div_cancel_left₀ _ (hw x), add_sub_cancel_right]⟩


theorem continuous_gradient (t : ChartTests a p l)
    (sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U) :
    Continuous fun x => gradientAt (r x) := by
  have h := t.F.self (fun x => (r x).smooth_F.differentiableAt (by norm_num))
    (fun x => (r x).real_F)
  have g := h.continuous_contractions (lap := fun x => (r x).lap (r x).F)
    (pairing := fun x => (frame (r x) p l).Y) sections
    (fun i => (h.smooth i).of_le (by norm_num)) (fun x => (r x).contractions _
      ((r x).smooth_F.differentiableAt (by norm_num)) (r x).real_F)
  exact g.2.sqrt

end ChartTests

variable {M V κ : Type*} [MeasurableSpace M] [MetricSpace M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [Fintype κ]
  {μ : Measure M} {ν : Measure V} {r : M → NormalPair (Fin n) E}
  {a : PotentialAtlas κ μ ν r} {p B A D V₀ : ℝ}
  [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [MeasureTheory.Measure.IsAddHaarMeasure ν]

/-- The inverse trace moment (4.7) from three local tests, curvature,
volume and scalar bounds. No continuity assumption in a normal frame. -/
theorem from_atlas (hp : 1 < p) (hb : 0 ≤ B) (hn : 0 < n) (hv : 0 < V₀)
    (ha : ∀ x, |((r x).phi (r x).x).re| ≤ A) (hd : ∀ x, |((r x).F (r x).x).re| ≤ D)
    (hr : ∀ x i j, -B ≤ (r x).R i j) (vol : μ.real Set.univ ≤ V₀)
    (sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U)
    (h : ChartTests a p (parameters hp hb hn hv A D).l) :
    moment μ (p+1) (fun x => traceAt (r x)) ≤ (parameters hp hb hn hv A D).traceCost *
      (moment μ (2*(p+1)) (fun x => gradientAt (r x)) + 1) :=
  from_potentials p r hp hb hn hv ha hd hr vol (h.continuous_gradient sections)
    (.of_charts (h.regular sections) h)

end PCF.ContinuationEstimates.Static.Trace
