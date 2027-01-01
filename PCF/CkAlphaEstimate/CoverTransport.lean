module

public import PCF.CkAlphaEstimate.CoverTranslations
public import Kahler.CoordinateGenerator

/-! # Realizing spatial parameters by local changes of variables

The chart supplies an actual family of compactly supported spatial
translations. Pointwise stability of the two Banach spaces determines
the bounded pullbacks and their compatibility with the inclusion.
The remaining analytic conditions concern these fixed maps.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Function Set Filter
open scoped ContDiff Topology

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]
  [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log))

def strongEval (x : X) := (c.ev x).comp ι

theorem strongSep (u v : E) (e : ∀ x, c.strongEval x u = c.strongEval x v) : u = v :=
  (show Injective ι from c.injective) (c.sep _ _ e)

local notation "W" => Fin n → ℂ
variable {i : κ} {y : Fin n → ℂ}

namespace Stable
variable (t : ChartTranslation (a.e i) y)

theorem strong (b : W) : StableUnder c.strongEval (t.σ b).toEquiv :=
  c.coordinates.stable_action (σ := fun p => t.σ p) t.continuous
    (ComplexCover.smoothAction_translation t) (t.lipschitz (c.distance.chartBiLip i)) b _ rfl

theorem strong_inv (b : W) : StableUnder c.strongEval (t.σ b).toEquiv.symm :=
  c.coordinates.stable_action (σ := fun p => (t.σ p).symm) t.continuous_inv
    (ComplexCover.smoothAction_translation_inv t) (t.lipschitz_inv (c.distance.chartBiLip i)) b _ rfl

def act [CompleteSpace E] (b : W) : E ≃L[ℝ] E :=
  scalarPullback c.strongEval c.strongSep (t.σ b).toEquiv (strong c t b) (strong_inv c t b)

section

theorem weak (b : W) : StableUnder c.ev (t.σ b).toEquiv :=
  c.lower.stable (t.lipschitz (c.distance.chartBiLip i) b).choose_spec.self_of_nhds

theorem weak_inv (b : W) : StableUnder c.ev (t.σ b).toEquiv.symm :=
  c.lower.stable (t.lipschitz_inv (c.distance.chartBiLip i) b).choose_spec.self_of_nhds

def target [CompleteSpace F] (b : W) : F ≃L[ℝ] F :=
  scalarPullback c.ev c.sep (t.σ b).toEquiv (weak c t b) (weak_inv c t b)

variable [CompleteSpace F]

theorem target_eval (b : W) (v : F) (x : X) : c.ev x (target c t b v) = c.ev (t.σ b x) v :=
  scalarPullback_apply c.ev c.sep (t.σ b).toEquiv (weak c t b) (weak_inv c t b) v x

theorem weakCont : Continuous (fun z : W × F => target c t z.1 z.2) := by
  apply c.lower.continuous_pull (g := fun (p : W × F) => t.σ p.1)
    continuous_snd (t.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  · intro p
    obtain ⟨K,h⟩ := t.lipschitz (c.distance.chartBiLip i) p.1
    exact ⟨K,continuousAt_fst.eventually h⟩
  · exact fun p x => target_eval c t p.1 p.2 x

end

variable [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem act_eval (b : W) (v : E) (x : X) :
    c.ev x (ι (act c t b v)) = c.ev (t.σ b x) (ι v) :=
  scalarPullback_apply c.strongEval c.strongSep (t.σ b).toEquiv (strong c t b) (strong_inv c t b) v x

omit [CompleteSpace F] in
theorem strongCont : Continuous (fun z : W × E => act c t z.1 z.2) :=
  c.coordinates.continuous_action (σ := fun p => t.σ p) t.continuous
    (ComplexCover.smoothAction_translation t) (t.lipschitz (c.distance.chartBiLip i))
    (fun z => act_eval c t z.1 z.2)

omit [CompleteSpace F] in
theorem inverseCont : Continuous (fun z : W × E => (act c t z.1).symm z.2) :=
  c.coordinates.continuous_action (σ := fun p => (t.σ p).symm) t.continuous_inv
    (ComplexCover.smoothAction_translation_inv t) (t.lipschitz_inv (c.distance.chartBiLip i))
    (fun z => scalarPullback_symm_apply c.strongEval c.strongSep (t.σ z.1).toEquiv
      (strong c t z.1) (strong_inv c t z.1) z.2)

theorem compat (b : W) (v : E) : ι (act c t b v) = target c t b (ι v) := by
  apply c.sep
  intro x
  rw [act_eval c t, target_eval c t]

omit [CompleteSpace F] in
theorem unit (one : ∀ x, c.ev x (ι P.one) = 1) (b : W) : act c t b P.one = P.one := by
  apply c.strongSep
  intro x
  exact (act_eval c t b _ x).trans ((one _).trans (one x).symm)

omit [CompleteSpace F] in
theorem zero : act c t 0 = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  apply c.strongSep
  intro x
  exact (act_eval c t 0 _ x).trans (congrArg (fun y => c.ev y (ι v)) (t.zero x))

omit [CompleteSpace E] [CompleteSpace F] in
def generator : W → E →L[ℝ] W →L[ℝ] F :=
  c.coordinates.drift t (c.distance.chartBiLip i)

omit [CompleteSpace E] [CompleteSpace F] in
theorem smoothGenerator : ContDiff ℝ ∞ (generator c t) :=
  c.coordinates.smooth_drift t (c.distance.chartBiLip i)

theorem derivative (b : W) (u : E) :
    HasFDerivAt (fun d => target c t d (ι u)) (generator c t b (act c t b u)) b := by
  have ct : Continuous (fun d => act c t d u) :=
    (strongCont c t).curry_left (y := u)
  have d := c.coordinates.strict_orbit t (c.distance.chartBiLip i) u (v := fun p => act c t p u) ct
    (fun p => act_eval c t p u) b
  rw [show (fun p => target c t p (ι u)) = (fun p => ι (act c t p u)) from
    funext fun p => (compat c t p u).symm]
  exact d.hasFDerivAt

/-- Analytic properties of the two canonical pullbacks. On the projected
space use the realization appropriate to the chosen quotient by constants. -/
structure Coefficients where
  project : W → Y ≃L[ℝ] Y
  lap : ∀ z : W × E, (act c t z.1).symm z.2 ∈ P.U →
    ContDiffAt ℝ ∞ (fun q : W × E => (project q.1).toContinuousLinearMap.comp
      ((P.lap ((act c t q.1).symm q.2)).comp (act c t q.1).symm.toContinuousLinearMap)) z
  rhs : ∀ z : W × E, (act c t z.1).symm z.2 ∈ P.U →
    ContDiffAt ℝ ∞ (fun q : W × E => project q.1 (P.rhs ((act c t q.1).symm q.2))) z
  gauge : ∀ z : W × E, (act c t z.1).symm z.2 ∈ P.U → ∀ v : E,
    ContDiffAt ℝ ∞ (fun q : (W × E) × E =>
      P.gauge ((act c t q.1.1).symm q.1.2,(act c t q.1.1).symm q.2)) (z,v)
  density : ContDiffOn ℝ ∞ (fun z : W × E => target c t z.1 (log ((act c t z.1).symm z.2)))
    {z | (act c t z.1).symm z.2 ∈ P.U}

def change (co : Coefficients c t) (one : ∀ x, c.ev x (ι P.one) = 1) :
    P.CoordinateChange ι log W where
  act := act c t
  project := co.project
  zero := zero c t
  unit := unit c t one
  strongCont := strongCont c t
  inverseCont := inverseCont c t
  smoothLap := co.lap
  smoothRhs := co.rhs
  smoothGauge := co.gauge
  weak b := (target c t b).toContinuousLinearMap
  weak_zero v := c.sep _ _ (fun x => (target_eval c t 0 v x).trans
    (congrArg (fun y => c.ev y v) (t.zero x)))
  weakCont := weakCont c t
  compat := compat c t
  density := co.density
  generator := generator c t
  coefficients := smoothGenerator c t
  deriv := derivative c t

end Stable

variable [CompleteSpace E] [CompleteSpace F]

/-- The projected action and regularity of the conjugated coefficients
for each chart translation. `CoverChart.canonicalCoefficients` constructs
these data for the flow. -/
def ChartCoefficients : Prop :=
  ∀ i y (hy : y ∈ (a.e i).source),
    Nonempty (Stable.Coefficients c (chartTranslation (a.e i) y hy))

variable {c}

/-- The local evaluation rule follows from the actual action at the chart
center. The same displacement works for every admissible potential. -/
theorem Translations.of_charts (one : ∀ x, c.ev x (ι P.one) = 1)
    (laws : c.ChartCoefficients) :
    c.Translations := by
  intro i y hy
  let t := chartTranslation (a.e i) y hy
  obtain ⟨co⟩ := laws i y hy
  refine ⟨Stable.change c t co one, ?_⟩
  filter_upwards [t.local_eq] with b hb
  intro v
  exact (Stable.act_eval c t b v _).trans (congrArg (fun x => c.ev x (ι v)) hb)

end PCF.Flow.CoverModel
