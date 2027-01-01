module

public import Kahler.MovingOnBalls
public import Kahler.MongeAmpere.W3Reference
public import Kahler.PathDistance.D1PathBound
public import Kahler.BiholomorphicFamily
public import PCF.C0Estimate.CoverReferences
public import PCF.Continuation.CurveEstimate
public import PCF.Equation.InitialMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # References fixed before choosing the initial metric

Both long-time results use the same finite ball refinement. All
measurements of the initial data and all conclusions are made on the
original atlas. The smooth metric problem defaults to q = 4n and β = 1/4.
For little Hölder data choose q so the Morrey exponent exceeds β.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}

/-- Only named literature inputs on the given background and its fixed
signed forms. No time interval, coordinate measure or trajectory occurs. -/
structure GlobalReferences (b : a.Potential) (hb : b.Smooth)
    (β : ℝ := 1/4) (q : ℝ := 4*n) : Prop where
  spatial : n ≠ 1 → LCMA.SpatialInputs a.ballRefinement
  curve : n = 1 → b.RiemannianHeat
  lunardi : Schauder.Lunardi (2*n) β
  sobolev : b.SobolevReference
  curveSchauder : n = 1 → Schauder.Lunardi (2*n) (1 - 2 * (n : ℝ) / q)
  chenHe : 2 ≤ n → b.ChenHeReference q
  envelopes : b.onBalls.EnvelopeReferences hb.onBalls

/-- Convergence needs only three static comparisons in addition to the
existence inputs. In dimension one flat ∂̄ compactness follows from duality. -/
structure LimitReferences (b : a.Potential) : Prop where
  distance : (ComplexCover.Form.metric b.unitWedge).DarvasPathBound
  minimum : (ComplexCover.Form.metric b).BermanMinimum
  rigidity : (ComplexCover.Form.metric b).BermanUniqueness

/-- The family version of uniqueness can be applied without first
identifying the topology on the automorphism group. -/
theorem LimitReferences.of_family
    (distance : (ComplexCover.Form.metric b.unitWedge).DarvasPathBound)
    (minimum : (ComplexCover.Form.metric b).BermanMinimum)
    (rigidity : a.BermanFamily) : LimitReferences b :=
  ⟨distance,minimum,.of_family _ rigidity⟩

/-- Existence never uses this comparison. Both convergence proofs apply
it to the original, possibly non-unit, background. -/
theorem LimitReferences.darvas (extra : LimitReferences b) (hb : b.Smooth) :
    (ComplexCover.Form.metric b).DarvasComparison :=
  ComplexCover.Form.DarvasComparison.of_unitWedge hb
    (ComplexCover.Form.darvasPathBound_iff_unit.mp extra.distance)

namespace GlobalReferences

theorem exponents (hn : 0 < n) :
    2 * (n : ℝ) < 4*n ∧ 1 - 2 * (n : ℝ) / (4*n) = 1/2 := by
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · linarith
  · field_simp
    ring

theorem gap (hn : 0 < n) : (1:ℝ)/4 < 1 - 2 * (n : ℝ) / (4*n) := by
  rw [(exponents hn).2]
  norm_num

section VariableOrders
variable {hb : b.Smooth} {β q : ℝ} (ref : GlobalReferences b hb β q) (hn : 0 < n)
  (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include ref hn hd in
theorem curveHeat (one : n = 1) : b.HeatExistence :=
  (ref.curve one).existence hd.connected (by simpa using hn) hb.metricRegular

include ref hn hd in
theorem heat : b.HeatExistence :=
  (a.ballRechart.heatExistence_iff b).mp
    (background_heat b.onBalls hd.onBalls hb.onBalls hn ref.spatial
      (fun h => (ref.curveHeat hn hd h).onBalls))

include ref hn hd in
/-- Both branches give the same estimate at the exact Morrey exponent.
In dimension one the estimate needs only Lunardi on the fixed
background. The higher-dimensional branch uses Chen–He. -/
theorem potentialEstimateAt (hq : 2 * (n : ℝ) < q) :
    b.onBalls.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q)
      hd.onBalls.chartBiLip a.ballRefinement.cutoffs := by
  have dim : 0 < 2 * (n : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hn)
  have ha := sub_pos.mpr ((div_lt_one (dim.trans hq)).mpr hq)
  by_cases one : n = 1
  · exact curve_potentialEstimate ν hd.onBalls hb.onBalls one hq
      ((ref.curveSchauder one).complex hn ha (ComplexCover.morrey_lt_one hn hq le_rfl))
  · have high : 2 ≤ n := by omega
    have den := (ref.chenHe high).power.density high
    have w3 := (den.global.rechart a.ballRechart hb).estimate.localize
      a.ballRefinement.cutoffs ν
    exact w3.potentialEstimate ν hd.onBalls hb.onBalls hn hq ha le_rfl
      a.ballRefinement.cutoffs

include ref hn hd in
/-- The two moving inequalities on the chosen unit balls. Both existence
and local stability use this same transfer of the reference estimates. -/
theorem movingOnBalls :
    UniformMovingPoincare (b.onBalls.energyFamily a.ballRefinement.cutoffs ν) ∧
    UniformMovingSobolev n (b.onBalls.energyFamily a.ballRefinement.cutoffs ν) := by
  exact ref.sobolev.onBalls ν hd hb (Fintype.card_fin n) hn

/-- All continuation data are fixed before choosing an initial potential. -/
noncomputable def data (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    (chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt).ContinuationData ν :=
  continuation b.onBalls ν hd.onBalls hb.onBalls hn pos lt ref.spatial
    (fun h => (ref.curveHeat hn hd h).onBalls) (ref.lunardi.complex hn pos lt)
    (ref.movingOnBalls hn hd ν).1 (ref.movingOnBalls hn hd ν).2 hq hgap
    (ref.potentialEstimateAt hn hd ν hq)

theorem estimates (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    (ref.data hn hd ν pos lt hq hgap).cover.Estimates :=
  ⟨(ref.data hn hd ν pos lt hq hgap).cover.staticEstimates_iff.mpr ref.envelopes,ref.spatial⟩

end VariableOrders

variable {hb : b.Smooth} (ref : GlobalReferences b hb) (hn : 0 < n)
  (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include ref hn hd in
theorem potentialEstimate :
    b.onBalls.PotentialEstimate ν (4*n) (1 - 2 * (n : ℝ) / (4*n))
      hd.onBalls.chartBiLip a.ballRefinement.cutoffs :=
  ref.potentialEstimateAt hn hd ν (exponents hn).1

include ref hn hd in
/-- Theorem 6.5 at a represented initial potential. Use the same
continuation data as for convergence, without its additional inputs. -/
theorem global {φ : X → ℝ} {u₀ : a.Potential} (rep : b.Represents u₀ φ) :
    ∃ U, GeometricSolution b ν φ U ∧ (a.SmoothScalar φ → UniqueClassical b ν φ U) := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  let r := a.ballRechart
  let est := ref.lunardi.complex hn pos lt
  have gain := ref.potentialEstimate hn hd ν
  obtain ⟨pb,sb⟩ := ref.movingOnBalls hn hd ν
  have curve := fun h => (ref.curveHeat hn hd h).onBalls
  let d := continuation b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ref.spatial curve est pb sb (exponents hn).1 (gap hn) gain
  have stat : d.cover.StaticEstimates := d.cover.staticEstimates_iff.mpr ref.envelopes
  obtain ⟨u,sol,energy⟩ := NormalizedChart.global b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ref.spatial curve est pb sb (exponents hn).1 (gap hn) gain stat _
    (admissible ν hd.onBalls hb.onBalls hn pos lt rep.onBalls)
  have init := funext (initial_value ν hd.onBalls hb.onBalls hn pos lt rep.onBalls)
  have geo := sol.geometric d init ⟨_,rep.onBalls⟩ energy
  exact ⟨_,geo.of_rechart r,fun sm => UniqueClassical.of_rechart r
    (sol.classical d.smooth d.heat geo (r.compatible.smoothScalar_iff.mpr sm))⟩

end GlobalReferences
end PCF.Flow
