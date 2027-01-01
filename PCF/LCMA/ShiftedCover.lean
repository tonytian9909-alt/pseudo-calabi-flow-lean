module

public import PCF.LCMA.Cover
public import Kahler.Shifted
public import Kahler.CoverTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The two classical resolvents from unshifted Poisson data

The trace source is C² by the chart formulas for the two metrics.
Existence and uniqueness hold for every positive time scale. Uniform
decay of oscillation and a uniform upper estimate for the trace
solution remain separate analytic questions.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ} {u v : X → ℝ}
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A projected problem at one metric. Its definition has no time scale. -/
abbrev SlicePoisson (g : b.SameClass) (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Shifted.Projected g.val (fun x => Real.exp (b.ratio g.val x)) E Y

theorem Approx.shifted_iff (ht : 0 < t) :
    Approx g t u v ↔
      ∀ x, t⁻¹ * v x - Real.exp (b.ratio g.val x) * g.val.laplacian v x = t⁻¹ * u x := by
  constructor
  · intro eq x
    rw [← eq x, mul_sub, inv_mul_cancel_left₀ ht.ne']
  · intro eq x
    have e := congrArg (fun r => t * r) (eq x)
    simpa only [mul_sub, mul_inv_cancel_left₀ ht.ne'] using e

theorem twice_trace_source (b u : a.Potential) :
    a.Twice (fun x => Real.exp (b.ratio u x) * Wedge.trace (b.frame u x).w) := by
  have eq : (fun x => Wedge.trace (b.frame u x).w) = fun x => ((b.frame u x).T 0).re := by
    funext x
    exact congrArg Complex.re (b.frame u x).value.symm
  intro i
  have h := (b.smooth_ratio u i).exp.mul (b.smooth_frame_T u i)
  rw [← eq] at h
  exact h

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  [CompleteSpace E] [CompleteSpace Y]

include w ν in
theorem Approx.exists_unique (p : SlicePoisson g E Y) (ht : 0 < t) (hu : a.Twice u) :
    ∃! v, a.Twice v ∧ Approx g t u v := by
  have hf : a.Twice (fun x => t⁻¹ * u x) := fun i => contDiffOn_const.mul (hu i)
  simp_rw [Approx.shifted_iff ht]
  exact p.solve w ν (inv_pos.mpr ht) (fun _ => Real.exp_pos _) hf

include w ν in
theorem trace_exists_unique (p : SlicePoisson g E Y) (ht : 0 < t) :
    ∃! z, a.Twice z ∧ ∀ x, t⁻¹ * z x - Real.exp (b.ratio g.val x) * g.val.laplacian z x =
      Real.exp (b.ratio g.val x) * Wedge.trace (b.frame g.val x).w :=
  p.solve w ν (inv_pos.mpr ht) (fun _ => Real.exp_pos _) (twice_trace_source b g.val)

/-- Two-sided bounds for all classical trace solutions. -/
def UniformTrace (d : Family H X) (p : H → b.SameClass) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ z, a.Twice z →
        (∀ x, t⁻¹ * z x - Real.exp (d.F h x) * (p h).val.laplacian z x =
          Real.exp (d.F h x) * d.trace h x) → ∀ x, 0 ≤ z x ∧ z x ≤ C * t ^ η

/-- Only estimates, quantified over classical solutions. Neither
condition asserts existence of a solution or a family of solutions. -/
structure CoverEstimates (d : Family H X) (p : H → b.SameClass) : Prop where
  trace : UniformTrace d p
  decay : UniformDecay d p

include w ν in
theorem CoverEstimates.resolvent {d : Family H X} {p : H → b.SameClass}
    (est : CoverEstimates d p) (poisson : ∀ h, SlicePoisson (p h) E Y)
    (density : ∀ h, b.ratio (p h).val = d.F h)
    (trace : ∀ h x, Wedge.trace (b.frame (p h).val x).w = d.trace h x) :
    CoverResolvent d p where
  solve h _ ht _ _ hu := (Approx.exists_unique w ν (poisson h) ht hu).exists
  decay := est.decay
  trace B hB := by
    obtain ⟨η,C,hη,hη₁,hC,bound⟩ := est.trace B hB
    refine ⟨η,C,hη,hη₁,hC,?_⟩
    intro h hf t ht ht₁
    obtain ⟨z, hz, eq⟩ := (trace_exists_unique w ν (poisson h) ht).exists
    simp_rw [density h, trace h] at eq
    exact ⟨z, hz, eq, fun x => (bound h hf t ht ht₁ z hz eq x).2⟩

end PCF.LCMA
