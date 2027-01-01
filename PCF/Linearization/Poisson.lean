module

public import PCF.ShortTime.Elliptic
public import PCF.Linearization.Classical

/-! # Realizing the negative Fréchet derivative of the elliptic solver

Only scalar and Hessian evaluation of the original elliptic problem
are required. The first variations of both the equation and the
normalization are consequences.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Poisson
open Filter Set MeasureTheory
open scoped Topology Matrix.Norms.Operator ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Poisson E Y)
  {a : E}

/-- The lower-order operator of (5.14). -/
def variation (a : E) : E →L[ℝ] E := -fderiv ℝ P.pressure a

variable [CompleteSpace E] [CompleteSpace Y]

theorem continuous_variation : ContinuousOn P.variation P.U := by
  have p : ContDiffOn ℝ ∞ P.pressure P.U := fun _ hu =>
    (P.smooth_pressure hu).contDiffWithinAt
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen P.op).mp p).2.continuousOn.neg

/-- The same bounded Hessian evaluation H reads both the potential
increment and the pressure. The original equation holds throughout U. -/
theorem variation_equation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ha : a ∈ P.U) (v : E) (g : E → Matrix ι ι ℂ) (H : E →L[ℝ] Matrix ι ι ℂ)
    {R : Matrix ι ι ℂ} {m : ℝ} (dg : HasFDerivAt g H a) (hg : IsUnit (g a).det)
    (p : ∀ y ∈ P.U, IsPressure (g y) (H (P.pressure y)) R m) :
    IsVariation (g a) (H (P.pressure a)) R (H v) (H (P.variation a v)) := by
  let z (s : ℝ) := a + s • v
  have h : HasDerivAt z v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a)
  have z₀ : z 0 = a := by simp [z]
  have e : ∀ᶠ s : ℝ in 𝓝 0, IsPressure (g (z s)) (H (P.pressure (z s))) R m := by
    filter_upwards [h.continuousAt.eventually (P.op.mem_nhds (z₀.symm ▸ ha))] with s hs
    exact p _ hs
  have d := (show HasFDerivAt g H (z 0) by rwa [z₀]).comp_hasDerivAt 0 h
  have dp := H.hasFDerivAt.comp a ((P.smooth_pressure ha).differentiableAt (by simp)).hasFDerivAt
  rw [← z₀] at dp
  have dt : HasDerivAt (fun s => H (P.pressure (z s))) (-H (P.variation a v)) 0 := by
    simpa only [variation, neg_apply, map_neg, neg_neg,
      ContinuousLinearMap.comp_apply, z₀] using! dp.comp_hasDerivAt 0 h
  have r := IsPressure.variation (g := fun s => g (z s)) (p := fun s => H (P.pressure (z s)))
    e d dt (by rwa [z₀])
  rwa [z₀] at r

/-- If evaluating the original pressure in C(M) gives (3.7), the
variation computed by the implicit function theorem satisfies (5.7). -/
theorem variation_normalized {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (ha : a ∈ P.U) (v : E) (ev : E →L[ℝ] C(M,ℝ))
    {V : ℝ} (hn : ∀ y ∈ P.U, (∫ x, Real.exp (ev (P.pressure y) x) ∂μ) = V) :
    (∫ x, ev (P.variation a v) x * Real.exp (ev (P.pressure a) x) ∂μ) = 0 := by
  let z (s : ℝ) := a + s • v
  have d (s : ℝ) : HasDerivAt z v s := by
    simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add a)
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  let I := z ⁻¹' P.U
  have ho : IsOpen I := P.op.preimage cz
  have h₀ : 0 ∈ I := by change z 0 ∈ P.U; simpa [z]
  let p (s : ℝ) (x : M) := ev (P.pressure (z s)) x
  let q (s : ℝ) (x : M) := ev (P.variation (z s) v) x
  have cp : ContinuousOn P.pressure P.U :=
    fun _ hy => (P.smooth_pressure hy).continuousAt.continuousWithinAt
  have map : MapsTo (fun y : ℝ × M => z y.1) (I ×ˢ univ) P.U := fun _ hy => hy.1
  have hp : ContinuousOn (Function.uncurry p) (I ×ˢ univ) :=
    (ev.continuous.comp_continuousOn
      (cp.comp (cz.comp continuous_fst).continuousOn map)).eval continuousOn_snd
  have hq : ContinuousOn (Function.uncurry q) (I ×ˢ univ) :=
    (ev.continuous.comp_continuousOn
      ((P.continuous_variation.comp (cz.comp continuous_fst).continuousOn map).clm_apply
        continuousOn_const)).eval continuousOn_snd
  have hd (s : ℝ) (hs : s ∈ I) (x : M) : HasDerivAt (fun j => p j x) (-q s x) s := by
    let e := (ContinuousMap.evalCLM ℝ x).comp ev
    have dp := e.hasFDerivAt.comp (z s)
      ((P.smooth_pressure hs).differentiableAt (by simp)).hasFDerivAt
    simpa only [p, q, e, variation, neg_apply, ContinuousLinearMap.comp_apply,
      map_neg, neg_neg] using! dp.comp_hasDerivAt s (d s)
  have n := pressure_normalization_deriv (ν := μ) (p := p) (Q := q) (I := I)
    (r := 0) (V := V)
  rw [ho.interior_eq] at n
  simpa only [p,q,z,zero_smul,add_zero] using n h₀ hp hq hd (fun s hs => hn _ hs)

end PCF.ParabolicTheory.Poisson
