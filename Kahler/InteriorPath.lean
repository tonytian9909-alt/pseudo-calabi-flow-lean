module

public import Kahler.WeakSecondLp
public import Kahler.InteriorLpReference
import Kahler.InteriorBalls
import Kahler.InteriorContinuity
import Kahler.ChartTestDifferential
import Kahler.TraceLp
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Continuous Sobolev paths from interior estimates

Use Lᵖ classes on the same open set for every slice. The value,
differential and ordered Hessian are those of one function. A proof
of continuity of the second derivative in the uniform norm is never
required.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set Filter Schauder
open scoped ENNReal Topology

section Convergence
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {I : Set ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The representative of a difference may depend on both parameters. -/
theorem continuous_toLp_of_sub_moment {g : ℝ → X → F} {D : ℝ → ℝ → X → F}
    (ht : p ≠ ∞) (mem : ∀ t ∈ I, MemLp (g t) p μ)
    (diff : ∀ t ∈ I, ∀ s ∈ I, g t - g s =ᵐ[μ] D t s)
    (lim : ∀ s ∈ I, Tendsto (fun t => ∫ y, ‖D t s y‖ ^ p.toReal ∂μ)
      (𝓝[I] s) (𝓝 0)) :
    Continuous (fun t : I => (mem t t.property).toLp (g t)) := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ht
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have sub : Tendsto (fun t : I => (t : ℝ)) (𝓝 s) (𝓝[I] s.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousAt,
      Eventually.of_forall fun t => t.property⟩
  have root := ((lim s s.property).comp sub).rpow_const (p := p.toReal⁻¹)
    (Or.inr (inv_pos.mpr hp).le)
  rw [Real.zero_rpow (inv_pos.mpr hp).ne'] at root
  refine root.congr fun t => ?_
  have eq : ⇑((mem t t.property).toLp (g t) - (mem s s.property).toLp (g s)) =ᵐ[μ] D t s :=
    (Lp.coeFn_sub _ _).trans (((mem t t.property).coeFn_toLp.sub
      (mem s s.property).coeFn_toLp).trans (diff t t.property s s.property))
  simp only [Function.comp_apply, ← lp_moment_of_ae ht eq, Real.rpow_rpow_inv (norm_nonneg _) hp.ne']

end Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {I : Set ℝ} {U V : Set E} {u : ℝ → E → ℝ}

/-- Strong continuity in all three Lᵖ components. The derivative
representatives are fixed by the weak differential identities. -/
def ContinuousW2pOn (ν : Measure E) (U : Set E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (I : Set ℝ) (u : ℝ → E → ℝ) : Prop :=
  ∃ (v : I → Lp ℝ p (ν.restrict U))
    (d : I → Lp ((E →L[ℝ] ℝ) × Hess E) p (ν.restrict U)),
    Continuous v ∧ Continuous d ∧ ∀ t : I,
      ⇑(v t) =ᵐ[ν.restrict U] u t ∧
      HasWeakDifferentialOn ν U (u t) (fun y => (d t y).1) ∧
      HasWeakSecondOn ν U (fun y => (d t y).1) (fun y => (d t y).2)

theorem ContinuousW2pOn.slice {ν : Measure E} (h : ContinuousW2pOn ν U p I u)
    {t : ℝ} (ht : t ∈ I) : InW2pOn ν U p (u t) := by
  obtain ⟨v,d,_,_,rep⟩ := h
  let s : I := ⟨t,ht⟩
  obtain ⟨e,hg,hb⟩ := rep s
  have m := Lp.memLp (d s)
  exact ⟨(Lp.memLp (v s)).ae_eq e,_,m.fst,hg,_,m.snd,hb⟩

section Classical
variable [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- A classical family of solutions of a linear elliptic equation.
The spatial regularity is pointwise in time, and the source may vary.
Only the interior constant needs to be uniform. -/
theorem continuousW2pOn_of_interior {A : ℝ → E → Hess E →L[ℝ] ℝ} {f : ℝ → E → ℝ} {C : ℝ}
    (hp : 1 < p) (ht : p ≠ ∞) (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    (ca : ContinuousOn (Function.uncurry A) (I ×ˢ closure V))
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ closure V))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ closure V))
    (reg : ∀ t ∈ I, ∀ y ∈ closure V, ContDiffAt ℝ 2 (u t) y)
    (eq : ∀ t ∈ I, ∀ y ∈ V, A t y (fderiv ℝ (fderiv ℝ (u t)) y) = f t y)
    (est : ∀ t ∈ I, InteriorMomentAt ν p.toReal U V (A t) C) :
    ContinuousW2pOn ν U p I u := by
  have hp' : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ht hp
  have inc := sub.trans (subset_closure (s := V))
  have m (t) (h : t ∈ I) : MemLp (u t) p (ν.restrict U) :=
    memLp_of_continuousOn_closure ν hc
      (fun y hy => (reg t h y (inc hy)).continuousAt.continuousWithinAt)
  have j (t) (h : t ∈ I) : MemLp (derivativePair (u t)) p (ν.restrict U) :=
    memLp_of_continuousOn_closure ν hc
      (fun y hy => (continuousAt_derivativePair (reg t h y (inc hy))).continuousWithinAt)
  refine ⟨fun t => (m t t.property).toLp _,fun t => (j t t.property).toLp _,?_,?_,?_⟩
  · apply continuous_toLp_of_sub_moment (D := fun t s => u t - u s) ht m
      (fun _ _ _ _ => EventuallyEq.rfl)
    intro s hs
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using
      moment_sub_tendsto ν (zero_lt_one.trans hp') hc (cu.mono (prod_mono_right inc)) hs
  · refine continuous_toLp_of_sub_moment (D := fun t s => derivativePair (u t - u s))
      ht j ?_ (fun _ hs => interior_moment_tendsto hp' op compact ca cu cf reg eq est hs)
    intro t h s hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact (derivativePair_sub (reg t h y (inc (subset_closure hy)))
      (reg s hs y (inc (subset_closure hy)))).symm
  · intro t
    have r : ContDiffOn ℝ 2 (u t) U := fun y hy =>
      (reg t t.property y (inc (subset_closure hy))).contDiffWithinAt
    have e := (j t t.property).coeFn_toLp
    have fst := e.symm.mono fun _ h => congrArg Prod.fst h
    have snd := e.symm.mono fun _ h => congrArg Prod.snd h
    have weak : HasWeakDifferentialOn ν U (u t) (fderiv ℝ (u t)) :=
      hasWeakDirectionalOn_of_c1 ν ho (r.of_le (by norm_num))
    exact ⟨(m t t.property).coeFn_toLp,weak.congr EventuallyEq.rfl fst,
      (hasWeakSecondOn_of_c1 ν ho (r.fderiv_of_isOpen ho (by norm_num))).congr fst snd⟩

end Classical

end Kahler
