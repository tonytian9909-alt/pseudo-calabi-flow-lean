module

public import Kahler.GradientCofactor
public import Kahler.RealTest
public import PCF.W1pEstimate.Static.PressureFlux
public import PCF.W1pEstimate.Static.PressureMixedParts
import Mathlib.Tactic.Ring

/-! # The signed mixed pressure flux

Start with W = exp(K Z²) and the positive mixed slot ∂P ⊗ ∂̄P.
Differentiating the matrix density gives −M₃, and differentiating
the weight gives +M₂. The sum is W(T − M₃ + M₂). Only algebraic
contractions are transported from the moving normal frame. The
divergence is computed in fixed coordinates before applying Stokes.
-/
@[expose] public section
noncomputable section

namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler ComplexHessian MatrixCalculus RealFlux PotentialChart ScalarHessian Matrix
open MeasureTheory Measure
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Signed
variable (X Y : ι → E) (K : ℝ) {x : E} {u f : E → ℂ} {P Z : E → ℝ}
  {ρ T ZF M₃ : ℝ}

/-- Local product rule in a chart whose volume density is ρ at x.
Here ZF is the mixed contraction of ∂Z and ∂̄F before the factor 2KZ. -/
theorem mixed_divergence (hu : ContDiffAt ℝ 3 u x) (hg : IsUnit (gram X Y u x).det)
    (hp : ContDiffAt ℝ 2 (complexify P) x) (hf : ContDiffAt ℝ 2 f x)
    (hz : DifferentiableAt ℝ Z x)
    (hZ : Contractions X Y (gradientCofactor X Y (gram X Y u) (complexify P)) f
      (complexify Z) x ρ T ZF)
    (hP : pair X Y (mixedCofactor (gram X Y u) (gram X Y (complexify P))) f P x = ρ * M₃) :
    let A := gradientCofactor X Y (gram X Y u) (complexify P)
    (∑ k, fderiv ℝ ((fun y => Real.exp (K * Z y ^ 2)) * components (coeff X Y A f) k)
      x (dirs X Y k)) = ρ * (Real.exp (K * Z x ^ 2) * (T - M₃ + 2*K*Z x * ZF)) := by
  have hw : DifferentiableAt ℝ (fun y => Real.exp (K * Z y ^ 2)) x := by
    simp only [sq]
    exact ((differentiableAt_const K).fun_mul (hz.fun_mul hz)).exp
  have rp : ∀ᶠ y in 𝓝 x, conj (complexify P y) = complexify P y :=
    Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _
  refine (divergence_weighted_gradientCofactor_at X Y hu hg hp rp hf hw).trans ?_
  rw [hZ.hessian, pair_exp_sq X Y _ f K hz,
    hZ.real_pair (v := Z) Filter.EventuallyEq.rfl]
  have e : (fun y => (complexify P y).re) = P := rfl
  rw [e, hP]
  ring

end Signed

variable {M V κ : Type*} [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}
  {P F U Z : M → ℝ} {P₀ F₀ U₀ Z₀ : M → E → ℂ}

namespace Chart
variable (c : Chart μ ν s χ)

def mixedDensity (P : M → ℝ) := gradientCofactor c.X c.Y c.g (c.pull P)

theorem smooth_mixedDensity (hp : ContDiffOn ℝ 2 (P ∘ c.param) c.U) :
    ContDiffOn ℝ 1 (c.mixedDensity P) c.U :=
  c.isOpen.contDiffOn_iff.mpr fun y hy =>
    contDiff_gradientCofactor c.X c.Y (c.smooth_g y hy) (c.unit y hy)
      ((smooth_complexify hp).contDiffAt (c.isOpen.mem_nhds hy))

/-- Reality recovers the holomorphic covector from the antiholomorphic
one in the ordinary pressure test. No additional change of frame is needed. -/
theorem pressure_grad (t : c.Transforms P U P₀ U₀) (y : V) (hy : y ∈ c.U)
    (hp : DifferentiableAt ℝ (c.pull P) y)
    (dp : DifferentiableAt ℝ (P₀ (c.param y)) (s (c.param y)).x)
    (rp : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (P₀ (c.param y) z) = P₀ (c.param y) z) :
    let x := c.param y
    grad c.X c.Y (c.pull P) y =
      (c.change y hy).A *ᵥ grad (s x).X (s x).Y (P₀ x) (s x).x := by
  exact ((t y hy).self dp rp hp (Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _)).du

/-- The mixed slot changes by the same congruence as a complex Hessian. -/
theorem gradient_change (t : c.Transforms P U P₀ U₀) (y : V) (hy : y ∈ c.U)
    (hp : DifferentiableAt ℝ (c.pull P) y)
    (dp : DifferentiableAt ℝ (P₀ (c.param y)) (s (c.param y)).x)
    (rp : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (P₀ (c.param y) z) = P₀ (c.param y) z) :
    let x := c.param y
    let A := (c.change y hy).A
    gradientProduct c.X c.Y (c.pull P) y =
      A * gradientProduct (s x).X (s x).Y (P₀ x) (s x).x * Aᴴ := by
  intro x A
  rw [gradientProduct, c.pressure_grad t y hy hp dp rp, (t y hy).df,
    ← vecMul_transpose (A.map conj), ← vecMulVec_mul, ← mul_vecMulVec]
  rfl

/-- Reuse the changes of frame of the two ordinary fluxes for the trace
and for the derivative of either U or Z. -/
theorem gradient_contractions {B : M → ℝ} {B₀ : M → E → ℂ}
    (tp : c.Transforms P B P₀ B₀) (tf : c.Transforms F U F₀ U₀) (y : V) (hy : y ∈ c.U)
    (hp : DifferentiableAt ℝ (c.pull P) y)
    (dp : DifferentiableAt ℝ (P₀ (c.param y)) (s (c.param y)).x)
    (rp : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (P₀ (c.param y) z) = P₀ (c.param y) z)
    (df : DifferentiableAt ℝ (F₀ (c.param y)) (s (c.param y)).x)
    (rf : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (F₀ (c.param y) z) = F₀ (c.param y) z) :
    let x := c.param y
    Contractions c.X c.Y (c.mixedDensity P) (c.pull F) (c.pull B) y (c.density y)
      (mixedTrace (s x) (P₀ x) (F₀ x)) (mixedAlong (s x) (P₀ x) (B₀ x) (F₀ x)) := by
  intro x
  let r := s x
  have h : Contractions r.X r.Y (gradientCofactor r.X r.Y r.g₀ (P₀ x))
      (F₀ x) (B₀ x) r.x 1 (mixedTrace r (P₀ x) (F₀ x))
      (mixedAlong r (P₀ x) (B₀ x) (F₀ x)) := by
    constructor <;> rw [one_mul]
    · exact r.base_gradientCofactor_trace dp rp _
    · exact r.base_coeff_gradientCofactor dp rp _ df rf
  let m := c.change y hy
  have t : TestChange m.A r.X r.Y (F₀ x) (B₀ x) r.x c.X c.Y (c.pull F) (c.pull B) y :=
    ⟨(tf y hy).hessian, (tp y hy).du, (tf y hy).df⟩
  exact h.change t (MatrixCalculus.mixedCofactor_change m.unit m.metric
    (c.gradient_change tp y hy hp dp rp)) (c.density_eq y hy)

/-- The row divergence contains the mixed Hessian of P. -/
theorem hessian_pair (tp : c.Transforms P U P₀ U₀) (tf : c.Transforms F U F₀ U₀)
    (y : V) (hy : y ∈ c.U)
    (hp : DifferentiableAt ℝ (c.pull P) y)
    (dp : DifferentiableAt ℝ (P₀ (c.param y)) (s (c.param y)).x)
    (rp : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (P₀ (c.param y) z) = P₀ (c.param y) z)
    (df : DifferentiableAt ℝ (F₀ (c.param y)) (s (c.param y)).x)
    (rf : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (F₀ (c.param y) z) = F₀ (c.param y) z) :
    let x := c.param y
    pair c.X c.Y (mixedCofactor c.g (gram c.X c.Y (c.pull P))) (c.pull F)
      (P ∘ c.param) y = c.density y * mixedHessian (s x) (P₀ x) (F₀ x) := by
  intro x
  let r := s x
  let H := gram r.X r.Y (P₀ x)
  let C := mixedCofactor r.g₀ H
  have h : Contractions r.X r.Y C (F₀ x) (P₀ x) r.x 1
      (C r.x * gram r.X r.Y (F₀ x) r.x).trace.re (mixedHessian r (P₀ x) (F₀ x)) := by
    constructor <;> rw [one_mul]
    exact r.base_coeff_mixedCofactor H _ df rf
  let m := c.change y hy
  have t : TestChange m.A r.X r.Y (F₀ x) (P₀ x) r.x c.X c.Y (c.pull F) (c.pull P) y :=
    ⟨(tf y hy).hessian, c.pressure_grad tp y hy hp dp rp, (tf y hy).df⟩
  have h' := h.change (C' := mixedCofactor c.g (gram c.X c.Y (c.pull P))) t
    (MatrixCalculus.mixedCofactor_change m.unit m.metric (tp y hy).hessian) (c.density_eq y hy)
  exact h'.real_pair Filter.EventuallyEq.rfl

end Chart

/-- The mixed Green identity uses the frame changes already needed by
the ordinary pressure and density fluxes. The only new compatibility
condition is the action of the unweighted mixed flux on cutoffs. -/
theorem Signed.mixedFlux.of_atlas [Fintype κ] [BorelSpace M] [CompactSpace M]
    [IsFiniteMeasure μ] [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
    (a : Atlas κ μ ν s) (K : ℝ)
    (dp : ∀ x, DifferentiableAt ℝ (P₀ x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P₀ x y) = P₀ x y)
    (df : ∀ x, DifferentiableAt ℝ (F₀ x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F₀ x y) = F₀ x y)
    (hp : ∀ i, ContDiffOn ℝ 2 (P ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 1 (U ∘ (a.chart i).param) (a.chart i).U)
    (hz : ∀ i, ContDiffOn ℝ 1 (Z ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (F ∘ (a.chart i).param) (a.chart i).U)
    (tu : ∀ i, (a.chart i).Transforms P U P₀ U₀)
    (tz : ∀ i, (a.chart i).Transforms P Z P₀ Z₀)
    (tf : ∀ i, (a.chart i).Transforms F U F₀ U₀)
    (cut : a.Compatible (fun i => (a.chart i).mixedDensity P) F 1)
    (cu : Continuous U) (cz : Continuous Z)
    (ct : Continuous (fun x => mixedTrace (s x) (P₀ x) (F₀ x)))
    (c₁ : Continuous (fun x => mixedAlong (s x) (P₀ x) (U₀ x) (F₀ x)))
    (c₂ : Continuous (fun x => 2*K*Z x * mixedAlong (s x) (P₀ x) (Z₀ x) (F₀ x)))
    (c₃ : Continuous (fun x => mixedHessian (s x) (P₀ x) (F₀ x))) :
    Signed.mixedFlux μ U (fun x => Real.exp (K * Z x ^ 2))
      (fun x => mixedTrace (s x) (P₀ x) (F₀ x))
      (fun x => mixedAlong (s x) (P₀ x) (U₀ x) (F₀ x))
      (fun x => 2*K*Z x * mixedAlong (s x) (P₀ x) (Z₀ x) (F₀ x))
      (fun x => mixedHessian (s x) (P₀ x) (F₀ x)) := by
  let W := fun x => Real.exp (K * Z x ^ 2)
  have cw : Continuous W := (continuous_const.mul (cz.pow 2)).rexp
  have hw := cut.mul cw
  rw [mul_one] at hw
  refine hw.green hu hf (fun i => (contDiffOn_const.mul ((hz i).pow 2)).exp)
    (fun i => (a.chart i).smooth_mixedDensity (hp i)) ?_ ?_ cu
    (cw.mul ((ct.sub c₃).add c₂)) (cw.mul c₁)
  · intro i y hy
    let c := a.chart i
    have hn := c.isOpen.mem_nhds hy
    have hP := (smooth_complexify (hp i)).contDiffAt hn
    have dP := hP.differentiableAt (by norm_num)
    have hZ := c.gradient_contractions (tz i) (tf i) y hy dP (dp _) (rp _) (df _) (rf _)
    have hH := c.hessian_pair (tu i) (tf i) y hy dP (dp _) (rp _) (df _) (rf _)
    exact Signed.mixed_divergence c.X c.Y K ((smooth_complexify c.smooth).contDiffAt hn)
      (c.unit y hy) hP ((smooth_complexify (hf i)).contDiffAt hn)
      (((hz i).contDiffAt hn).differentiableAt one_ne_zero) hZ hH
  · intro i y hy c
    have dP := ((smooth_complexify (hp i)).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
      (by norm_num)
    have hU := c.gradient_contractions (tu i) (tf i) y hy dP (dp _) (rp _) (df _) (rf _)
    rw [hU.real_pair (v := U ∘ c.param) Filter.EventuallyEq.rfl]
    exact mul_left_comm _ _ _

end PCF.ContinuationEstimates.Static.Pressure
