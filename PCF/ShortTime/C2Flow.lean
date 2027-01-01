module

public import PCF.ShortTime.PressurePath
public import Kahler.RicciTracePotential
public import Kahler.ComplexHessianMap
import Kahler.IntervalDerivativeLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

/-! # Chen–Zheng's scalar equation with a C² potential on the given cover

The pressure law is separated from the time equation. The spatial
constant is determined by the velocity through F − P, so these estimates
are independent of the choice of normalization. Only one-sided time
derivatives are requested at the two ends of a closed interval.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler MatrixCalculus ComplexHessian Set Higher MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder

variable {n : ℕ} {κ X : Type*} [TopologicalSpace X] {a : ComplexCover (Fin n) κ X}

/-- No spatial derivatives of P are assumed in the evolution equation. -/
structure C2Evolution (b : a.Potential) (I : Set ℝ) (φ P v : ℝ → X → ℝ) : Prop where
  reg : ∀ t ∈ I, a.Twice (φ t)
  cont : ContinuousOn (Function.uncurry φ) (I ×ˢ univ)
  second : ∀ i, ContinuousOn
    (Function.uncurry fun t => fderiv ℝ (fderiv ℝ (φ t ∘ a.e i))) (I ×ˢ (a.e i).source)
  pos : ∀ t ∈ I, ∀ i y, y ∈ (a.e i).source →
    (b.metric i y + a.hessian (φ t) i y).PosDef
  speed : ContinuousOn (Function.uncurry v) (I ×ˢ univ)
  time : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun r => φ r x) (v t x) I t
  velocity : ∀ t ∈ I, ∀ x, v t x = b.relativeDensity (φ t) x - P t x

/-- Classical pressure slices, as used in the smooth bootstrap. -/
structure C2Flow (b : a.Potential) (I : Set ℝ) (m : ℝ) (φ P v : ℝ → X → ℝ) : Prop
    extends C2Evolution b I φ P v where
  pressure : ∀ t ∈ I, a.Twice (P t)
  poisson : ∀ t ∈ I, ∀ i y, y ∈ (a.e i).source →
    let G := b.metric i y + a.hessian (φ t) i y
    relativeReal G (a.hessian (P t) i y) = relativeReal G (b.chartRicci i y) - m

/-- One fixed exponent for all pressure slices, using weak Hessians. -/
structure SobolevFlow (ν : Measure (Point n)) (q : ENNReal)
    (b : a.Potential) (I : Set ℝ) (m : ℝ) (φ P v : ℝ → X → ℝ) : Prop
    extends C2Evolution b I φ P v where
  poisson : ∀ t ∈ I, ∀ i, SolvesTraceLocally ν (a.e i).source q
    (fun y => b.metric i y + a.hessian (φ t) i y) (P t ∘ a.e i)
    (fun y => relativeReal (b.metric i y + a.hessian (φ t) i y) (b.chartRicci i y) - m)

variable {b : a.Potential} {I J : Set ℝ} {m s T : ℝ} {φ P v : ℝ → X → ℝ}

namespace C2Evolution

theorem mono (h : C2Evolution b I φ P v) (sub : J ⊆ I) : C2Evolution b J φ P v :=
  ⟨fun _ ht => h.reg _ (sub ht), h.cont.mono (prod_mono_left sub),
    fun i => (h.second i).mono (prod_mono_left sub), fun _ ht => h.pos _ (sub ht),
    h.speed.mono (prod_mono_left sub), fun _ ht x => (h.time _ (sub ht) x).mono sub,
    fun _ ht => h.velocity _ (sub ht)⟩

/-- Only the real time variable is extended. At every time of interest
the entire spatial function is unchanged. No equation is required
outside the interval. -/
theorem lift_time (h : C2Evolution b (Icc s T) φ P v) (st : s < T) :
    ∃ ψ, EqOn ψ φ (Icc s T) ∧ C2Evolution b (Icc s T) ψ P v ∧
      ∀ t ∈ Icc s T, ∀ x, HasDerivAt (fun r => ψ r x) (v t x) t := by
  choose f eq d using fun x => exists_interval_derivative_lift (f := fun t => φ t x)
    (v := fun t => v t x) st (fun t ht => h.time t ht x)
  let ψ (t : ℝ) (x : X) := f x t
  have e : EqOn ψ φ (Icc s T) := fun _ ht => funext fun x => eq x ht
  refine ⟨ψ,e,⟨?_,h.cont.congr (fun z hz => congrFun (e hz.1) z.2),?_,?_,h.speed,
    fun t ht x => (d x t ht).hasDerivWithinAt,?_⟩,fun t ht x => d x t ht⟩
  · intro t ht
    rw [e ht]
    exact h.reg t ht
  · intro i
    refine (h.second i).congr fun z hz => ?_
    simp only [Function.uncurry, e hz.1]
  · intro t ht
    rw [e ht]
    exact h.pos t ht
  · intro t ht
    rw [e ht]
    exact h.velocity t ht

theorem coefficients (h : C2Evolution b I φ P v) (i : κ) :
    ContinuousOn (fun z : ℝ × Point n => a.hessian (φ z.1) i z.2) (I ×ˢ (a.e i).source) := by
  refine (fromRealSecond.continuous.comp_continuousOn (h.second i)).congr fun z hz => ?_
  exact gram_eq_fromRealSecond ((h.reg _ hz.1 i).contDiffAt ((a.e i).open_source.mem_nhds hz.2))

end C2Evolution

variable {ν : Measure (Point n)} {q : ENNReal}

theorem C2Flow.sobolev [ν.IsAddHaarMeasure] (h : C2Flow b I m φ P v) :
    SobolevFlow ν q b I m φ P v :=
  ⟨h.toC2Evolution, fun t ht i => SolvesTraceLocally.of_classical
    (fun _ hy => (h.pressure t ht i).contDiffAt ((a.e i).open_source.mem_nhds hy))
    (fun y hy => h.poisson t ht i y hy)⟩

theorem C2Flow.mono (h : C2Flow b I m φ P v) (sub : J ⊆ I) :
    C2Flow b J m φ P v :=
  ⟨h.toC2Evolution.mono sub, fun _ ht => h.pressure _ (sub ht), fun _ ht => h.poisson _ (sub ht)⟩

theorem C2Flow.lift_time (h : C2Flow b (Icc s T) m φ P v) (st : s < T) :
    ∃ ψ, EqOn ψ φ (Icc s T) ∧ C2Flow b (Icc s T) m ψ P v ∧
      ∀ t ∈ Icc s T, ∀ x, HasDerivAt (fun r => ψ r x) (v t x) t := by
  obtain ⟨ψ,e,l,d⟩ := h.toC2Evolution.lift_time st
  refine ⟨ψ,e,⟨l,h.pressure,?_⟩,d⟩
  intro t ht
  rw [e ht]
  exact h.poisson t ht

theorem SobolevFlow.mono (h : SobolevFlow ν q b I m φ P v) (sub : J ⊆ I) :
    SobolevFlow ν q b J m φ P v :=
  ⟨h.toC2Evolution.mono sub, fun _ ht => h.poisson _ (sub ht)⟩

theorem SobolevFlow.lift_time (h : SobolevFlow ν q b (Icc s T) m φ P v) (st : s < T) :
    ∃ ψ, EqOn ψ φ (Icc s T) ∧ SobolevFlow ν q b (Icc s T) m ψ P v ∧
      ∀ t ∈ Icc s T, ∀ x, HasDerivAt (fun r => ψ r x) (v t x) t := by
  obtain ⟨ψ,e,l,d⟩ := h.toC2Evolution.lift_time st
  refine ⟨ψ,e,⟨l,?_⟩,d⟩
  intro t ht
  rw [e ht]
  exact h.poisson t ht

end PCF.ParabolicTheory
