module

public import LCMA.ProjectedNesting
public import LCMA.ProjectedVolumes
public import LCMA.HigherLog
public import Kahler.TerminalRadius
public import Kahler.QuadraticEnergy
public import Kahler.ObstacleEnergy
import Mathlib.Tactic.Positivity

/-! # The volume average from energy comparison on a quadratic domain

Two nested obstacles and their mass bounds are constructed at each step.
The quadratic energy comparison uses only local pluripotential theory,
independently of the metric family, the number of steps or any capacities.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler InverseCapacity ComplexCover Set MeasureTheory Metric

variable {m : ℕ}
local notation "Y" => (Fin m → ℂ)

/-- The only ambient domain used in this reduction. It is the
Euclidean ball of radius 4√m. The inner balls use the sup norm. -/
def energyBall (q : Y) := quadraticDomain q ((m:ℝ)*16)

/-- Bedford–Taylor Proposition 5.1 is needed only for the obstacles
in the fixed outer domain. -/
def AmbientGap (m : ℕ) : Prop :=
  ∀ q : Fin m → ℂ, ∀ MA, LocalOperator (energyBall q) MA → NegligibleGap (energyBall q) MA

variable {Ω : ℕ → Set (Fin m → ℂ)} {q : Fin m → ℂ} {r V : ℕ → ℝ} {C : ℝ}

/-- The terminal bound uses only the last inner ball. -/
theorem average_of_nested (hm : 0 < m)
    (bt : LocalBedfordTaylor m) (rel : RelativeReferences m) (gap : AmbientGap m)
    (maximal : LocalMaximality m) (weighted : WeightedBedfordTaylor m)
    (nest : NestedDomains Ω (fun j => C * V j / r j ^ (m+1))) (init : Ω 0 = ball q 3)
    (hc : 0 < C) (hr : ∀ j, 0 < r j)
    {J : ℕ} {L : ℝ} (last : ∀ MA, LocalOperator (energyBall q) MA →
      relativeCapacity (psh (energyBall q)) MA (obstacleSet (energyBall q) (Ω J)) ≠ ⊤ →
      radius m (obstacleCapacity (energyBall q) MA (Ω J)) ≤ L * J) :
    (∑ j ∈ Finset.range J, (r j ^ (m+1) / V j) ^ (((m+1:ℕ):ℝ)-1)⁻¹) ≤
      (ProjectedVolumes.factor (m+1) C * L) * J := by
  let D := energyBall q
  have dom : Hyperconvex D := hyperconvex_quadraticDomain q (by positivity)
  have inside : closure (Ω 0) ⊆ D := by
    rw [init]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_quadraticDomain hm q)
  obtain ⟨MA,ma⟩ := bt.measures dom.isOpen
  obtain ⟨h,ord,amb⟩ := nest.ambient rel hm dom inside ma (gap q MA ma)
  let E (j : ℕ) := obstacleCapacity D MA (Ω j)
  have ex (j) := nest.consecutive bt j
  let M (j) := (ex j).choose
  let c (j) := obstacleCapacity (Ω j) (M j) (Ω (j+1))
  have pos (j) : 0 < c j := (ex j).choose_spec.2.2.1
  have hv (j) : 0 < V j := by
    by_contra! h
    exact (pos j).not_ge ((ex j).choose_spec.2.2.2.trans
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le h)
        (pow_nonneg (hr j).le _)))
  have extremal (j) : Extremal MA m (h j) (E j) := (amb j).2.2.2.2.2
  obtain ⟨pshρ,contρ,negρ⟩ := quadraticBarrier_spec q ((m:ℝ)*16)
  have cmp := quadratic_energy_comparison bt weighted q (R := (m:ℝ)*16) (by positivity) ma
    (rel.comparison hm D dom MA ma)
  have chain : ProjectedVolumes.Chain MA (m+1) r V C J h E c := by
    refine ⟨fun j _ => extremal j,fun j _ => pos j,fun j _ => (ex j).choose_spec.2.2.2,?_⟩
    intro j _
    have u := nest.hyper j
    obtain ⟨P,obs⟩ := cmp.obstacle pshρ contρ negρ hm dom.isOpen ma maximal
      (rel.support hm D dom MA ma) (gap q MA ma) u.isOpen u.bounded u.isConnected.nonempty
      ((nest.closure_subset j).trans inside) (nest.inside j)
      (ex j).choose_spec.1 (ex j).choose_spec.2.1
      (amb j).1 (amb (j+1)).1 (ord (Nat.le_succ _))
      (radius_pos m (extremal j).pos) (height_pos m (pos j))
    exact ⟨P,obstacleSet D (Ω (j+1)),obs⟩
  exact chain.average (by omega) hc (fun j _ => hr j) (fun j _ => hv j)
    (last MA ma (amb J).2.2.2.2.1)

variable {κ X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover (Fin (m+1)) κ X}
  {b : a.Potential}

omit [CompactSpace X] [Nonempty X] in
/-- Lemma 5.13 from the nested domains. No assumptions
on the implicit-step volumes or the terminal capacities remain. -/
theorem volumeAverage_of_nesting (hm : 0 < m)
    (bt : LocalBedfordTaylor m) (rel : RelativeReferences m) (gap : AmbientGap m)
    (maximal : LocalMaximality m) (weighted : WeightedBedfordTaylor m)
    (domains : ∀ B : ℝ, 0 ≤ B → ProjectedNesting b (SmoothClass.family b volume)
      (fun i : SmoothClass b => i.val) B) : AveragedUnitVolumes b volume := by
  intro B hB
  obtain ⟨α,r,C,k,s,ha,h1,hr,ri,hc,hk,hs,make⟩ := domains B hB
  obtain ⟨L,hl,last⟩ := terminal_radius hm ha h1 hr hk hs
  refine ⟨α,r,ProjectedVolumes.factor (m+1) C * L,ha,h1,hr,ri,
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hl.le,?_⟩
  intro i hf J hj x
  obtain ⟨q,Ω,start,inside,nest⟩ := make i hf x
  refine average_of_nested hm bt rel gap maximal weighted nest start hc (fun j => by positivity) ?_
  intro MA ma fin
  have dom := hyperconvex_quadraticDomain q (show 0 < (m:ℝ)*16 by positivity)
  have sub : closure (Ω J) ⊆ energyBall q := by
    refine (nest.closure_subset J).trans ?_
    rw [start]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_quadraticDomain hm q)
  exact last q _ dom.isOpen (fun _ hx => le_of_lt hx) MA ma J hj _ (inside J) sub fin

end LCMA
