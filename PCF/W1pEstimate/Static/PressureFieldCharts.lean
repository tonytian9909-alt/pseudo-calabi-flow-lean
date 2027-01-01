module

public import PCF.W1pEstimate.Static.PressureFields
public import PCF.W1pEstimate.Static.PressureMixedFlux

/-! # One moving atlas for all pressure tests

Local functions are differentiated inside a fixed chart at a time.
Only after the change of frame do the scalar contractions become
functions on M. No regularity of a choice of eigenvectors is needed.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler ComplexHessian MatrixCalculus MeasureTheory Measure
open scoped ComplexConjugate Topology Matrix.Norms.Operator

variable {ι M E V κ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}

/-- The Hessian and ∂̄-covector of the first scalar do not involve
the second scalar. This avoids asking for the same change twice. -/
theorem Chart.Transforms.combine {c : Chart μ ν s χ} {f g u v : M → ℝ} {F G U W : M → E → ℂ}
    (hf : c.Transforms f u F U) (hg : c.Transforms g v G W) :
    c.Transforms f v F W :=
  fun y hy => ⟨(hf y hy).hessian, (hg y hy).du, (hf y hy).df⟩

variable [Fintype κ] (s) (P Z : M → E → ℂ) (K : ℝ)

def localU (x : M) := (s x).weightedNorm K (Z x) (P x)
def globalP (x : M) := (P x (s x).x).re
def globalF (x : M) := ((s x).reverseLogDensity (s x).x).re

namespace Atlas
variable {s} (a : Atlas κ μ ν s)

/-- Four changes of observable suffice for all four fluxes.
The assumptions concern local derivatives and cutoff compatibility. -/
structure Tests : Prop where
  hp : ∀ i, ContDiffOn ℝ 3 (globalP s P ∘ (a.chart i).param) (a.chart i).U
  hz : ∀ i, ContDiffOn ℝ 1 ((fields s P Z K).Z ∘ (a.chart i).param) (a.chart i).U
  hu : ∀ i, ContDiffOn ℝ 2 ((fields s P Z K).U ∘ (a.chart i).param) (a.chart i).U
  hf : ∀ i, ContDiffOn ℝ 2 (globalF s ∘ (a.chart i).param) (a.chart i).U
  uu : ∀ i, (a.chart i).Transforms (fields s P Z K).U (fields s P Z K).U
    (localU s P Z K) (localU s P Z K)
  pz : ∀ i, (a.chart i).Transforms (globalP s P) (fields s P Z K).Z P Z
  pd : ∀ i, (a.chart i).Transforms (globalP s P) (fields s P Z K).D P
    (fun x => (s x).complexLap (P x))
  fu : ∀ i, (a.chart i).Transforms (globalF s) (fields s P Z K).U
    (fun x => (s x).reverseLogDensity) (localU s P Z K)
  cutU : a.Compatible (fun i => cofactor (a.chart i).g) (fields s P Z K).U 1
  cutP : a.Compatible (fun i => cofactor (a.chart i).g) (globalP s P) 1
  cutM : a.Compatible (fun i => (a.chart i).mixedDensity (globalP s P)) (globalF s) 1
  cutF : a.Compatible (fun i => cofactor (a.chart i).g) (globalF s) 1

variable {P Z K a} [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]

omit [MeasurableSpace M] [TopologicalSpace M] [BorelSpace M] [CompactSpace M] in
private theorem real_density (x : M) :
    ∀ᶠ y in 𝓝 (s x).x, conj ((s x).reverseLogDensity y) = (s x).reverseLogDensity y :=
  (s x).real_reverseLogDensity

omit [MeasurableSpace M] [TopologicalSpace M] [BorelSpace M] [CompactSpace M] in
private theorem diff_density (x : M) :
    DifferentiableAt ℝ (s x).reverseLogDensity (s x).x :=
  (s x).smooth_reverseLogDensity.differentiableAt (by norm_num)

theorem Tests.grad (h : a.Tests P Z K)
    (hp : ∀ x, ContDiffAt ℝ 3 (P x) (s x).x)
    (hz : ∀ x, DifferentiableAt ℝ (Z x) (s x).x)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (Z x y) = Z x y)
    (c : (fields s P Z K).Regular) :
    let t := fields s P Z K
    Green μ t.U (fun x => t.W x * t.L x) t.G := by
  let t := fields s P Z K
  have hd (x : M) : DifferentiableAt ℝ (localU s P Z K x) (s x).x :=
    (s x).diff_weightedNorm K (hp x) (hz x)
  have hr (x : M) : ∀ᶠ y in 𝓝 (s x).x, conj (localU s P Z K x y) = localU s P Z K x y :=
    (s x).real_weightedNorm K (P x) (rz x)
  have he : (fun x => (s x).normalLap (localU s P Z K x)) = (fun x => t.W x * t.L x) := by
    funext x
    exact (mul_div_cancel₀ _ (Real.exp_pos _).ne').symm
  have e : (fun x => (s x).normalPairing (localU s P Z K x) (localU s P Z K x)) = t.G :=
    funext fun x => (s x).normalPairing_self _
  have q := h.cutU.ordinary (fun i => (h.hu i).of_le (by norm_num)) h.hu h.uu hd hr
    c.cu (he.symm ▸ (c.cw.mul c.cl : Continuous (fun x => t.W x * t.L x))) (e.symm ▸ c.cg)
  rw [he, e] at q
  exact q

theorem Tests.density (h : a.Tests P Z K) (c : (fields s P Z K).Regular) :
    let t := fields s P Z K
    Green μ t.U t.ΔF t.uF :=
  h.cutF.ordinary (fun i => (h.hu i).of_le (by norm_num)) h.hf h.fu
    diff_density real_density c.cu c.cΔ c.cuf

theorem Tests.pressure (h : a.Tests P Z K)
    (dp : ∀ x, DifferentiableAt ℝ (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (c : (fields s P Z K).Regular) :
    let t := fields s P Z K
    Signed.pressureFlux μ K t.U t.W t.D t.Z t.zP t.pD t.uP :=
  Signed.pressureFlux.of_atlas a K dp rp h.hp (fun i => (h.hu i).of_le (by norm_num)) h.hz
    (fun i => (h.pz i).combine (h.uu i)) h.pz h.pd h.cutP c.cu c.cz c.cd c.czp c.cpd c.cup

/-- Assemble all four Green formulas from the same partition. -/
theorem Tests.identities (h : a.Tests P Z K)
    (hp : ∀ x, ContDiffAt ℝ 3 (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hz : ∀ x, DifferentiableAt ℝ (Z x) (s x).x)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (Z x y) = Z x y)
    (c : (fields s P Z K).Regular) : (fields s P Z K).Identities μ K := by
  have dp (x : M) := (hp x).differentiableAt (by norm_num)
  refine ⟨h.grad hp hz rz c, h.pressure dp rp c, h.density c, ?_⟩
  exact Signed.mixedFlux.of_atlas a K dp rp diff_density real_density
    (fun i => (h.hp i).of_le (by norm_num)) (fun i => (h.hu i).of_le (by norm_num))
    h.hz h.hf (fun i => (h.pz i).combine (h.uu i)) h.pz h.fu h.cutM
    c.cu c.cz c.ct c.c₁ c.c₂ c.c₃

end Atlas
end PCF.ContinuationEstimates.Static.Pressure
