module

public import LCMA.VolumeTail
public import LCMA.SmoothEstimates
import Kahler.BackgroundConnected
import Mathlib.Tactic.Positivity

/-! # Logarithmic regularity in higher dimensions from (5.22)

The geometric estimate proved in LCMA.DomainAverage involves only the implicit-step
balls, with the same reference measure as the weak equation. In
particular it has no right hand side, test function or unknown solution.
It is kept separate from the literature hypotheses.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory LogBands LogModulus

variable {κ X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν
local notation "d" => SmoothClass.family b ν
local notation "p" => fun h : SmoothClass b => h.val
local notation "D" => rescaled (p)

/-- The uniform geometric estimate of Lemma 5.13 for smooth metrics
in a fixed class. Only one geometric sequence is required. -/
def AveragedUnitVolumes : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ α r L : ℝ, 0 < α ∧ α < 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ L ∧
    ∀ h : SmoothClass b, (∀ x, |(d).F h x| ≤ B) → ∀ J : ℕ, 1 ≤ J →
      VolumeAverage μ ((D) h) (fun i => α^i*r) n L J

/-- The exponent of (1.11b) and a common bound for both norms.
All normalized weak solutions are measured in the background. -/
def UniformHigherLog : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ → ∀ m K : ℝ, (n:ℝ)-1 < m → 0 ≤ K →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ {u f : X → ℝ}, ChartSolution ν g u f →
        Integrable (fun x => |f x| ^ n * height f x ^ m) μ →
        (∫ x, |f x| ^ n * height f x ^ m ∂μ) ≤ K →
        LogRepresentative ν b u ((m-(n:ℝ)+1)/n) L

variable {b} {w : a.Partition} {ν}

/-- The logarithmic estimate and the capacity construction use the same
implicit metrics at every scale. The latter also uses the local barriers. -/
theorem SmoothClass.control_with_barriers
    (hn : 2 ≤ n) (hd : b.BackgroundDistance) (hb : b.Smooth)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (osc : PotentialOscillation b) (spatial : SpatialInputs a) (aux : b.AffineMA)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (poisson : ∀ i : SmoothClass b, SlicePoisson i.val E Y)
    (B : ℝ) (hB : 0 ≤ B) :
    SpatialControl (d) (p) μ B (D) ∧ FixedBarriers (d) (p) B (D) := by
  have geo : SpatialGeometry b := ⟨spatial,b.isRiemannian_of_background hd⟩
  have dim : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact geo.control_with_barriers w hd.connected (.of_smooth hb aux (fun i => i.property))
    (fun i => .of_smooth hb aux i.property) (fun _ => rfl) (by omega) osc
    (.of_smooth hb aux (fun i => slicePoisson_tests w ν (poisson i)) (fun i => i.property))
    pi B hB

/-- Both the controls and the weak estimates use the same slice.
The small initial scale is obtained by dropping a fixed prefix
independently of the slice, not by changing the ratio of the radii. -/
theorem UniformWeakEstimates.higher_log (e : UniformWeakEstimates b w ν)
    (hn : 2 ≤ n) (hd : b.BackgroundDistance) (hb : b.Smooth)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (osc : PotentialOscillation b) (spatial : SpatialInputs a) (aux : b.AffineMA)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (poisson : ∀ i : SmoothClass b, SlicePoisson i.val E Y)
    (avg : AveragedUnitVolumes b ν) : UniformHigherLog b ν := by
  intro l Λ hl le m K hm hK
  have dim : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have ctl := (SmoothClass.control_with_barriers hn hd hb pi osc spatial aux poisson
    _ (logCap_nonneg l Λ)).1
  obtain ⟨S,hs,_,build⟩ := ctl.log_bands w ν (fun _ => rfl) dim
  obtain ⟨α,r,L,hα,ha,hr,_,hL,all⟩ := avg _ (logCap_nonneg l Λ)
  obtain ⟨q,A,hq,small,hA,vol⟩ := VolumeAverage.shrink hα ha hr hL hs all
  obtain ⟨C,hc,band⟩ := build α q A hα ha hq small hA
  obtain ⟨s,est⟩ := e l Λ hl le
  let β := (m - (n:ℝ) + 1) / n
  let H := coefficient β Λ C (K ^ (n:ℝ)⁻¹)
  have dim' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < β := div_pos (by linarith only [hm]) (by linarith only [dim'])
  have ph : 0 ≤ H := coefficient_nonneg pos (hl.le.trans le) hc.le (Real.rpow_nonneg hK _)
  have ds := s.smoothing_nn
  have ps := s.pos
  refine ⟨(1+s.D)*H + (2+s.D)*H*s.α ^ (-β),by positivity,?_⟩
  intro g sm rho u f sol int cap
  let i : SmoothClass b := ⟨g,sm⟩
  have bd (x) : |(d).F i x| ≤ logCap l Λ := abs_le_logCap hl (rho x).1 (rho x).2
  have eq := est g sm rho
  have high : Fintype.card (Fin n) ≠ 1 := by omega
  have mm : (if Fintype.card (Fin n) = 1 then 1 else (Fintype.card (Fin n):ℝ)-1) < m := by
    rw [ite_eq_right high,Fintype.card_fin]
    exact hm
  have goal := eq.log_endpoint_of_band sol (by omega) mm hK hc.le
  simp only [Fintype.card_fin] at band goal
  have single := band i bd (vol i bd) (poisson i) eq.toWeakEstimates
    (sol.source_measurable w ν) (m := m) (by linarith only [dim',hm]) hK
  have result := goal (single int cap)
  rw [show exponent n m = β from ite_eq_right (by omega : n ≠ 1)] at result
  exact result

end LCMA
