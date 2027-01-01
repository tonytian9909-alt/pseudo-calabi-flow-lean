module

public import Kahler.CofactorChange
public import Kahler.CutoffCurve

/-! # Continuity in moving frames via fixed charts

Trace and squared norm computations with a varying choice of frame
reduce to matrix products in one chart. Only pointwise congruence
relations are needed, so the change of frame may be discontinuous.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexHessian MatrixCalculus
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace MatrixCalculus

theorem continuousAt_trace_re {D : Type*} [TopologicalSpace D]
    {F : D → Matrix ι ι ℂ} {x : D} (h : ContinuousAt F x) :
    ContinuousAt (fun y => (F y).trace.re) x :=
  ((Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.continuous.continuousAt.comp h).re

theorem contDiffAt_adjoint {F : E → Matrix ι ι ℂ} {x : E} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n F x) : ContDiffAt ℝ n (fun y => (F y)ᴴ) x :=
  contDiffAt_entries.mpr fun i j =>
    Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_entries.mp h j i)

theorem trace_adjoint_re (H : Matrix ι ι ℂ) :
    (H * Hᴴ).trace.re = ∑ i, ∑ j, ‖H i j‖^2 := by
  simp only [Matrix.trace, Complex.re_sum, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

variable [DecidableEq ι] {G H A G' H' : Matrix ι ι ℂ}

/-- Trace relative to a metric is unchanged by joint congruence. -/
theorem relative_trace_change (ha : IsUnit A.det) (hg : G' = A * G * Aᴴ)
    (hh : H' = A * H * Aᴴ) :
    ((G')⁻¹ * H').trace = (G⁻¹ * H).trace := by
  rw [hh, trace_congruence, hg, inv_congruence ha]

/-- Squared norm of a mixed Hessian. The two copies of the inverse
metric come from the two covariant indices. -/
theorem relative_square_change (ha : IsUnit A.det) (hg : G' = A * G * Aᴴ)
    (hh : H' = A * H * Aᴴ) :
    ((G')⁻¹ * H' * (G')⁻¹ * (H')ᴴ).trace = (G⁻¹ * H * G⁻¹ * Hᴴ).trace := by
  have hi : Aᴴ * (G')⁻¹ * A = G⁻¹ := by rw [hg, inv_congruence ha]
  have he : (H')ᴴ = A * Hᴴ * Aᴴ := by
    rw [hh, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [he, trace_congruence, hh, ← hi]
  simp only [mul_assoc]

end MatrixCalculus

namespace RealFlux
/-- Divide out the volume only inside the coordinate domain. -/
theorem continuousOn_of_density {D : Type*} [TopologicalSpace D]
    {Ω : Set D} {ρ e b : D → ℝ} (ho : IsOpen Ω) (hρ : ∀ x ∈ Ω, ContinuousAt ρ x)
    (hp : ∀ x ∈ Ω, 0 < ρ x) (hb : ∀ x ∈ Ω, ContinuousAt b x)
    (he : ∀ x ∈ Ω, b x = ρ x * e x) :
    ContinuousOn e Ω := by
  refine fun x hx => ContinuousAt.continuousWithinAt ?_
  refine ((hb x hx).div (hρ x hx) (hp x hx).ne').congr ?_
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (congrArg (· / ρ y) (he y hy)).trans (mul_div_cancel_left₀ _ (hp y hy).ne')

variable {Ω : Set E} {ρ e b : E → ℝ}
variable (X Y : ι → E) {C : E → Matrix ι ι ℂ} {f : E → ℂ} {u : E → ℝ}

theorem continuousOn_pairing (ho : IsOpen Ω) (hρ : ∀ x ∈ Ω, ContinuousAt ρ x)
    (hp : ∀ x ∈ Ω, 0 < ρ x)
    (hc : ContDiffOn ℝ 1 C Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (h : ∀ x ∈ Ω, pair X Y C f u x = ρ x * e x) : ContinuousOn e Ω :=
  continuousOn_of_density ho hρ hp (fun _ hx => continuousAt_pair X Y
    (hc.contDiffAt (ho.mem_nhds hx)) (hf.contDiffAt (ho.mem_nhds hx))
    (hu.contDiffAt (ho.mem_nhds hx))) h

theorem continuousOn_contractions (ho : IsOpen Ω) (hρ : ∀ x ∈ Ω, ContinuousAt ρ x)
    (hp : ∀ x ∈ Ω, 0 < ρ x)
    (hc : ContDiffOn ℝ 1 C Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (h : ∀ x ∈ Ω, Contractions X Y C f (fun y => (u y : ℂ)) x (ρ x) (b x) (e x)) :
    ContinuousOn b Ω ∧ ContinuousOn e Ω := by
  refine ⟨continuousOn_of_density ho hρ hp ?_ (fun x hx => (h x hx).hessian),
    continuousOn_pairing X Y ho hρ hp hc hf hu
      (fun x hx => (h x hx).real_pair Filter.EventuallyEq.rfl)⟩
  intro x hx
  have hn := ho.mem_nhds hx
  have h₁ := contDiff_gram X Y (hf.contDiffAt hn) (m := 0) (by norm_num)
  exact continuousAt_trace_re ((hc.contDiffAt hn).continuousAt.mul h₁.continuousAt)

end RealFlux
end Kahler
