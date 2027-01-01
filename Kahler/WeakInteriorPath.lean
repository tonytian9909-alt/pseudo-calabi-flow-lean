module

public import Kahler.WeakInteriorEstimate
import Kahler.InteriorContinuity
import Kahler.InteriorResidual
import Kahler.ChartWeakSecond
import Kahler.ChartTestDifferential
import Kahler.InteriorBalls
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Choose

/-! # Continuity in W²ᵖ for a family of strong elliptic solutions

Each time slice has weak spatial derivatives and satisfies the equation
almost everywhere. There is no hypothesis on the dependence in time of
either derivative or their norms. The coefficient error acts only on
the fixed slice at the time where continuity is proved.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Filter Schauder
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} {p : ℝ≥0∞} {U V Ω : Set E}

/-- Strong solution in the PDE sense of a non-divergence form equation.
The same differential occurs in both weak differentiation identities. -/
def SolvesW2pOn (ν : Measure E) (Ω : Set E) (p : ℝ≥0∞)
    (A : E → Hess E →L[ℝ] ℝ) (u f : E → ℝ) : Prop :=
  MemLp u p (ν.restrict Ω) ∧ ∃ D : E → (E →L[ℝ] ℝ) × Hess E,
    MemLp D p (ν.restrict Ω) ∧
    HasWeakDifferentialOn ν Ω u (fun x => (D x).1) ∧
    HasWeakSecondOn ν Ω (fun x => (D x).1) (fun x => (D x).2) ∧
    ∀ᵐ x ∂ν.restrict Ω, A x (D x).2 = f x

namespace SolvesW2pOn
variable {A : E → Hess E →L[ℝ] ℝ} {u f : E → ℝ}

theorem inW2p (h : SolvesW2pOn ν Ω p A u f) : InW2pOn ν Ω p u := by
  obtain ⟨m,_,d,g,k,_⟩ := h
  exact ⟨m,_,d.fst,g,_,d.snd,k⟩

theorem mono (h : SolvesW2pOn ν Ω p A u f) (sub : U ⊆ Ω) :
    SolvesW2pOn ν U p A u f := by
  obtain ⟨m,D,d,g,k,e⟩ := h
  have le : ν.restrict U ≤ ν.restrict Ω := Measure.restrict_mono sub le_rfl
  exact ⟨m.mono_measure le,D,d.mono_measure le,g.mono sub,k.mono sub,e.filter_mono (ae_mono le)⟩

end SolvesW2pOn

variable [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure]

theorem SolvesW2pOn.of_classical {A : E → Hess E →L[ℝ] ℝ} {u f : E → ℝ}
    (op : IsOpen Ω) (ck : IsCompact (closure Ω))
    (reg : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (eq : ∀ x ∈ Ω, A x (fderiv ℝ (fderiv ℝ u) x) = f x) :
    SolvesW2pOn ν Ω p A u f := by
  have r : ContDiffOn ℝ 2 u Ω := fun x hx => (reg x (subset_closure hx)).contDiffWithinAt
  exact ⟨memLp_of_continuousOn_closure ν ck
    (fun x hx => (reg x hx).continuousAt.continuousWithinAt),derivativePair u,
    memLp_of_continuousOn_closure ν ck
      (fun x hx => (continuousAt_derivativePair (reg x hx)).continuousWithinAt),
    hasWeakDirectionalOn_of_c1 ν op (r.of_le (by norm_num)),
    hasWeakSecondOn_of_c1 ν op (r.fderiv_of_isOpen op (by norm_num)),
    (ae_restrict_mem op.measurableSet).mono eq⟩


variable [Fact (1 ≤ p)]

/-- Interior continuity from a uniform estimate on *smooth* test functions.
No time regularity of the weak jets is assumed. -/
theorem continuousW2pOn_of_strong {A : ℝ → E → Hess E →L[ℝ] ℝ} {u f : ℝ → E → ℝ}
    {C : ℝ} {I : Set ℝ}
    (ht : p ≠ ∞) (hc : IsCompact (closure U)) (op : IsOpen V)
    (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    (oΩ : IsOpen Ω) (inside : closure V ⊆ Ω)
    (ca : ContinuousOn (Function.uncurry A) (I ×ˢ closure V))
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ closure V))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ closure V))
    (sol : ∀ t ∈ I, SolvesW2pOn ν Ω p (A t) (u t) (f t))
    (est : ∀ t ∈ I, InteriorMomentAt ν p.toReal U V (A t) C) :
    ContinuousW2pOn ν U p I u := by
  choose! D md grad hess eq using fun t h => (sol t h).2
  have uv := subset_closure.trans sub
  have vΩ := subset_closure.trans inside
  have le : ν.restrict V ≤ ν.restrict Ω := Measure.restrict_mono vΩ le_rfl
  have small : ν.restrict U ≤ ν.restrict Ω := Measure.restrict_mono (uv.trans vΩ) le_rfl
  have m (t) (h : t ∈ I) := (sol t h).1.mono_measure small
  have j (t) (h : t ∈ I) := (md t h).mono_measure small
  have pos := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ht
  refine ⟨fun t => (m t t.property).toLp _,fun t => (j t t.property).toLp _,?_,?_,?_⟩
  · apply continuous_toLp_of_sub_moment (D := fun t s => u t - u s) ht m
      (fun _ _ _ _ => EventuallyEq.rfl)
    intro s hs
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using
      moment_sub_tendsto ν pos hc (cu.mono (prod_mono_right (sub.trans subset_closure))) hs
  · apply continuous_toLp_of_sub_moment (D := fun t s => D t - D s) ht j
      (fun _ _ _ _ => EventuallyEq.rfl)
    intro s hs
    have err := residual_moment_tendsto (ν := ν) (B := fun t y => (D t y).2) ht compact op ca cf
      (fun t h => (md t h).snd.mono_measure le) (fun t h => (eq t h).filter_mono (ae_mono le)) hs
    have lim := ((moment_sub_tendsto ν pos compact cu hs).add err).const_mul C
    rw [zero_add,mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (.of_forall fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    have ct : ContinuousOn (A t) (closure V) :=
      ca.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨h,hx⟩)
    exact (est t h).weak_sub ht oΩ op compact inside uv ct (sol t h).1 (sol s hs).1
      (md t h) (md s hs) (grad t h) (grad s hs) (hess t h) (hess s hs)
  · intro t
    have e := (j t t.property).coeFn_toLp
    have fst := e.symm.mono fun _ h => congrArg Prod.fst h
    have snd := e.symm.mono fun _ h => congrArg Prod.snd h
    exact ⟨(m t t.property).coeFn_toLp,
      ((grad t t.property).mono (uv.trans vΩ)).congr EventuallyEq.rfl fst,
      ((hess t t.property).mono (uv.trans vΩ)).congr fst snd⟩

end Kahler
