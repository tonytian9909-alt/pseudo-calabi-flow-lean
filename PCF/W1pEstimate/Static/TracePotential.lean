module

public import Kahler.NormalPair
public import PCF.W1pEstimate.Static.TraceEstimate
import Mathlib.Tactic.Ring

/-! # The entire local inverse-trace test from two potentials

In (4.8)–(4.12) use a common, fixed background frame for the two
potentials. The mixed derivatives and the gradient of the inverse
trace are computed before applying the algebraic lower bound.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open Kahler ScalarHessian
open scoped ComplexConjugate Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair (Fin n) E) (p l : ℝ)

def exponent (z : E) : ℂ := ((-l : ℝ) : ℂ) * s.phi z + ((-p : ℝ) : ℂ) * s.F z
def weighted (z : E) := Complex.exp (exponent s p l z) * s.T z

/-- Frame components are computed from the actual derivatives. -/
def frame : LocalFrame n ℂ where
  a := s.a
  pos := s.pos
  f := s.hess s.F
  R := s.R
  y := s.y
  dF := grad s.X s.Y s.F s.x
  h := grad s.X s.Y (exponent s p l) s.x
  v := grad s.X s.Y (weighted s p l) s.x
  ΔT := s.lap s.T
  Δu := s.lap (weighted s p l)

theorem smooth_exponent : ContDiffAt ℝ 2 (exponent s p l) s.x :=
  (contDiffAt_const.mul (s.smooth_phi.of_le (by norm_num))).add (contDiffAt_const.mul s.smooth_F)

theorem real_exponent :
    ∀ᶠ z in 𝓝 s.x, conj (exponent s p l z) = exponent s p l z := by
  filter_upwards [s.real_F] with z hz
  simp only [exponent, NormalPair.phi, map_add, map_mul, map_sub, Complex.conj_ofReal,
    s.real, s.baseReal, hz]

theorem exponent_value :
    (exponent s p l s.x).re = -l*(s.phi s.x).re - p*(s.F s.x).re := by
  simp [exponent, sub_eq_add_neg]

theorem lap_exponent :
    s.lap (exponent s p l) = -l*((n : ℝ)-Wedge.trace s.w) - p*s.lap s.F := by
  have h := lap_linear s.X s.Y s.w (-l) (-p)
    (s.smooth_phi.of_le (by norm_num)) s.smooth_F
  change s.lap (exponent s p l) = -l*s.lap s.phi + -p*s.lap s.F at h
  rw [h, s.lap_phi, Fintype.card_fin]
  ring

/-- No inverse, product or derivative-commutation identities remain as inputs. -/
theorem frame_identities :
    (frame s p l).Identities p l (Real.exp (-l*(s.phi s.x).re - p*(s.F s.x).re)) := by
  refine ⟨s.symmetry, s.lap_T, ?_⟩
  have h := lap_exp_mul s.X s.Y s.w (smooth_exponent s p l) s.smooth_T
    (real_exponent s p l) s.real_T
  have ht : (s.T s.x).re = Wedge.trace s.w := by rw [s.value, Complex.ofReal_re]
  have hd : grad s.X s.Y s.T s.x = InverseTrace.gradient s.w s.y := funext s.dz_T
  rw [ht, hd, exponent_value] at h
  have hl := lap_exponent s p l
  unfold NormalPair.lap at hl
  rw [hl] at h
  exact h

open MeasureTheory

/-- All three functions are local scalar invariants. The choice of normal coordinates
at distinct points is independent. The global tests require the scalars to glue. -/
def weightAt := Real.exp (-l*(s.phi s.x).re - p*(s.F s.x).re)
def traceAt := (s.T s.x).re
def gradientAt :=
  let dF := grad s.X s.Y s.F s.x
  Real.sqrt (Wedge.metric s.w dF dF)

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {μ : Measure M}
  {B V : ℝ} (a : M → NormalPair (Fin n) E)

/-- For the geometric construction the local identities are theorems.
Only a curvature bound and the global continuity and Green tests enter here. -/
def FrameData.of_potentials (hr : ∀ x i j, -B ≤ (a x).R i j)
    (cg : Continuous fun x => gradientAt (a x))
    (h : FrameTests μ p l (fun x => weightAt (a x) p l) (fun x => traceAt (a x))
      (fun x => frame (a x) p l)) :
    FrameData ℂ n μ p l B (fun x => weightAt (a x) p l) (fun x => traceAt (a x))
      (fun x => gradientAt (a x)) where
  s x := frame (a x) p l
  tr x := by rw [traceAt, (a x).value, Complex.ofReal_re]; rfl
  grad x := (Real.sq_sqrt (Wedge.metric_nonneg (frame (a x) p l).w_nonneg
    (frame (a x) p l).dF)).symm
  curvature := hr
  identities x := frame_identities (a x) p l
  cg := cg
  positive _ := Real.exp_pos _
  nonneg _ := Real.sqrt_nonneg _
  tests := h

/-- (4.7) with the inverse trace, log density and gradient evaluated on potentials.
The weight and its exponent are fixed before testing, uniformly across slices. -/
theorem from_potentials [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]
    (hp : 1 < p) (hb : 0 ≤ B) (hn : 0 < n) (hv : 0 < V) {A D : ℝ}
    (ha : ∀ x, |((a x).phi (a x).x).re| ≤ A) (hd : ∀ x, |((a x).F (a x).x).re| ≤ D)
    (hr : ∀ x i j, -B ≤ (a x).R i j) (vol : μ.real Set.univ ≤ V)
    (cg : Continuous fun x => gradientAt (a x))
    (h : let L := (parameters hp hb hn hv A D).l
         FrameTests μ p L (fun x => weightAt (a x) p L) (fun x => traceAt (a x))
           (fun x => frame (a x) p L)) :
    moment μ (p+1) (fun x => traceAt (a x)) ≤ (parameters hp hb hn hv A D).traceCost *
      (moment μ (2*(p+1)) (fun x => gradientAt (a x)) + 1) :=
  from_frames hp hb hn hv ha hd vol (fun _ => rfl)
    (FrameData.of_potentials p _ a hr cg h)

end PCF.ContinuationEstimates.Static.Trace
