module

public import Kahler.HolderSpaces.ClassicalHolderRefinement
public import Kahler.PerturbedVolume
public import PCF.ShortTime.ClassicalDependence
public import PCF.ShortTime.ManifoldStrong
public import PCF.Stability.ManifoldStability
import Mathlib.Tactic.Linarith

/-! # The manifold Cauchy problem from ordinary C²ᐧα initial potentials

Use any fixed 0 < β < α < 1 for the solution. The input Hessian is only
required to satisfy ordinary Hölder inequalities. Positive definiteness
is tested on the original atlas, before refinement, and the value at
time zero is preserved without normalization. The centered and exponential
gauges both depend smoothly on the ordinary datum in the weaker path norms.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart Set
open scoped Manifold ContDiff

private theorem normed_sub_zero {E : Type*} [NormedAddCommGroup E] (x : E) : x - 0 = x :=
  sub_zero _

namespace NormalizedChart
variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {α β : ℝ} (pos : 0 < β) (gap : β < α) (lt : α < 1)

local notation "W" => a.ballRefinement.cutoffs

omit [Fintype κ] in
/-- Positivity uses the original test form ω + i∂∂̄φ. -/
theorem classical_mem_iff (z : (W).ClassicalHolder α) :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos (gap.trans lt)
    let L := (W).classicalToStrong hd.onBalls.chartBiLip pos gap lt
    L z ∈ c.domain ↔ (ComplexCover.Form.metric b).positivePerturbation
      ((W).classicalValue α z) :=
  a.ballRechart.positive_iff b (a.ballRechart.twice_iff.mp ((W).classical_reg z).1)

/-- A neighbourhood in the ordinary initial norm gives a uniform
estimate in the path norm of exponent β, including the weak velocity. -/
def ClassicalFamilies (z : (W).ClassicalHolder α) (T : ℝ) : Prop :=
  let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos (gap.trans lt)
  let L := (W).classicalToStrong hd.onBalls.chartBiLip pos gap lt
  InitialFamily L ((W).inclusion β) (c.Evolves ν) z T ∧
    InitialFamily L ((W).inclusion β) (c.ExponentialEvolves ν) z T

omit [Fintype κ] in
theorem classical_families {z : (W).ClassicalHolder α} {T : ℝ} :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos (gap.trans lt)
    let L := (W).classicalToStrong hd.onBalls.chartBiLip pos gap lt
    c.StableFamily ν (L z) T ∧ c.ExponentialFamily ν (L z) T →
      ClassicalFamilies ν hd hb hn pos gap lt z T := by
  intro c L h
  exact ⟨initialFamily_of_solutionFamily L h.1, initialFamily_of_solutionFamily L h.2⟩

/-- The same trajectories witness global solvability, finite-time
dependence and convergence under the additional properness inputs. -/
def ClassicalProblem (q : ℝ) : Prop :=
  let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos (gap.trans lt)
  let L := (W).classicalToStrong hd.onBalls.chartBiLip pos gap lt
  GlobalReferences b hb β q →
    ∀ z : (W).ClassicalHolder α,
      (ComplexCover.Form.metric b).positivePerturbation ((W).classicalValue α z) →
      ∃ u v, c.BothGauges ν (L z) u v ∧
        (∀ T : ℝ, 0 < T → ClassicalFamilies ν hd hb hn pos gap lt z T) ∧
        (LimitReferences b → (ComplexCover.Form.metric b).ProperModulo →
          ∃ w, PairedLimit b c u v w)

end NormalizedChart

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n)
  {α β : ℝ} (pos : 0 < β) (gap : β < α) (lt : α < 1)

/-- Both gauges on one positive interval. Only the heat and linear
Schauder inputs of the short-time theorem enter here. -/
theorem manifold_classical_short_time :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let W := h.atlas.ballRefinement.cutoffs
    b.onBalls.RiemannianHeat → Schauder.Lunardi (2*n) β →
      ∀ z : W.ClassicalHolder α,
        (ComplexCover.Form.metric b).positivePerturbation (W.classicalValue α z) →
          ∃ T : ℝ, 0 < T ∧ ClassicalFamilies volume b.chartMetric_background h.smooth
            hn pos gap lt z T := by
  intro h b
  let := b.chartMetric
  intro W heat sch z adm
  have mem := (classical_mem_iff volume b.chartMetric_background h.smooth hn pos gap lt z).mpr adm
  obtain ⟨T, ht, both⟩ := manifold_short_time K hn pos (gap.trans lt) heat sch _ mem
  exact ⟨T, ht, classical_families volume b.chartMetric_background h.smooth hn pos gap lt both⟩

theorem manifold_classical_of_orders {q : ℝ} (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    ClassicalProblem volume b.chartMetric_background h.smooth hn pos gap lt q := by
  intro h b
  let := b.chartMetric
  intro ref z adm
  have mem := (classical_mem_iff volume b.chartMetric_background h.smooth hn pos gap lt z).mpr adm
  obtain ⟨u,v,both,lim⟩ := manifold_strong_of_orders K hn pos (gap.trans lt) hq hgap ref _ mem
  refine ⟨u, v, both, fun T ht => ?_, lim⟩
  exact classical_families volume b.chartMetric_background h.smooth hn pos gap lt
    (both.2.2.2.2.2.2.1 T ht)

/-- The Sobolev order is fixed before any initial potential. -/
theorem manifold_classical_initial :
    ∃ q : ℝ, 2 * (n : ℝ) < q ∧ β < 1 - 2 * (n : ℝ) / q ∧
      let h := K.toForm.locallyKahler
      let b := h.potential
      letI := b.chartMetric
      ClassicalProblem volume b.chartMetric_background h.smooth hn pos gap lt q := by
  obtain ⟨q, _, hq, hgap, _, rfl⟩ := ComplexCover.morrey_orders hn pos (gap.trans lt)
  exact ⟨q, hq, hgap, manifold_classical_of_orders K hn pos gap lt hq hgap⟩

/-- A raw scalar function on the original manifold can be passed to both
flows without choosing any jets or a representative modulo constants. -/
theorem manifold_classical_potential {q : ℝ} (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let W := h.atlas.ballRefinement.cutoffs
    let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls
      hn pos (gap.trans lt)
    GlobalReferences b h.smooth β q → ∀ φ : X → ℝ,
      h.atlas.ChartC2Holder α φ → (ComplexCover.Form.metric b).positivePerturbation φ →
      ∃ z u v, (∀ x, c.ev x (W.inclusion β z) = φ x) ∧ c.BothGauges volume z u v ∧
        (LimitReferences b → (ComplexCover.Form.metric b).ProperModulo →
          ∃ w, PairedLimit b c u v w) := by
  intro h b
  let := b.chartMetric
  intro W c ref φ reg adm
  let z := W.ofChartHolder (reg.onBalls (pos.trans gap) W)
  let L := W.classicalToStrong b.chartMetric_background.onBalls.chartBiLip pos gap lt
  obtain ⟨u,v,both,_,lim⟩ := manifold_classical_of_orders K hn pos gap lt hq hgap ref z adm
  exact ⟨L z,u,v,fun _ => rfl,both,lim⟩

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Stability at a cscK background. The radius belongs to the ordinary
C²ᐧα space. The centered trajectory and its limit are measured in h²ᐧβ.
No properness assumption is used in this local stability statement. -/
theorem manifold_classical_stability {q : ℝ} (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) (crit : g.toForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let W := h.atlas.ballRefinement.cutoffs
    let L := W.classicalToStrong b.chartMetric_background.onBalls.chartBiLip pos gap lt
    let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls
      hn pos (gap.trans lt)
    GlobalReferences b h.smooth β q →
      ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ z : W.ClassicalHolder α, ‖z‖ ≤ ε →
        (ComplexCover.Form.metric b).positivePerturbation (W.classicalValue α z) ∧
        ∃ u v, c.BothGauges volume (L z) u v ∧ (∀ t ∈ Ici 0, ‖u t‖ < η) ∧
          ∃ w, ‖w‖ < η ∧ PairedLimit b c u v w := by
  intro h b
  let := b.chartMetric
  intro W L c ref η he
  obtain ⟨r, hr, near⟩ := manifold_stability_of_orders K hn pos (gap.trans lt) hq hgap crit ref η he
  have zero : ∀ x : W.Strong β, x - (0 : W.Strong β) = x :=
    fun x => normed_sub_zero x
  have hp : 0 < ‖L‖ + 1 := by positivity
  refine ⟨r / (‖L‖ + 1), div_pos hr hp, fun z hz => ?_⟩
  have small : ‖L z‖ ≤ r := by
    exact (L.le_opNorm z).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)).trans ((le_div_iff₀' hp).mp hz))
  obtain ⟨adm,u,v,both,stay,w,hw,lim⟩ := near (L z) (by simpa only [zero] using small)
  simp only [zero] at stay hw
  exact ⟨(classical_mem_iff volume b.chartMetric_background h.smooth hn pos gap lt z).mp adm,
    u,v,both,stay,w,hw,lim⟩

end PCF.Flow
