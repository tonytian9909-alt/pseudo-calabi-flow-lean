module

public import Kahler.PairSmoothingStep
import Kahler.Pluripotential.DecreasingApprox
import Mathlib.Tactic.Choose

/-! # Synchronized decreasing approximation on a compact neighborhood

One scale is chosen below both upper semicontinuity gaps at every step.
The order of the two functions and the prescribed support of their
difference therefore persist at every index.
-/
@[expose] public section
namespace Kahler.PairSmoothing
open Set MeasureTheory Metric Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v f h : E → ℝ} {K H L D : Set E} {ε δ : ℝ}

theorem Step.weaken (p : Step L δ u f) (le : δ ≤ ε) : Step L ε u f := by
  refine ⟨p.smooth,p.psh,p.strict,fun x hx => ?_⟩
  obtain ⟨y,hy,est⟩ := p.near x hx
  exact ⟨y,closedBall_subset_closedBall le hy,est.trans (add_le_add_right le _)⟩

private theorem below_barrier (cl : IsCompact L) (usc : UpperSemicontinuous u)
    (cont : Continuous h) (gap : ∀ x ∈ L, u x < h x) :
    ∃ a : ℝ, 0 < a ∧ ∀ f, Step L a u f → ∀ x ∈ L, f x < h x := by
  obtain ⟨a,ha,fit⟩ := usc_uniform_gap cl usc cont gap
  refine ⟨a,ha,fun f hf x hx => ?_⟩
  obtain ⟨y,hy,est⟩ := hf.near x hx
  exact est.trans_lt (fit x hx y hy)

private theorem limit {f : ℕ → E → ℝ} (usc : UpperSemicontinuous u)
    {ε : ℕ → ℝ} (small : Tendsto ε atTop (𝓝 0)) (step : ∀ j, Step L (ε j) u (f j))
    {x : E} (hx : x ∈ L) : Tendsto (fun j => f j x) atTop (𝓝 (u x)) := by
  refine tendsto_of_ball_upper (usc x) small (fun j => ((step j).strict x hx).le) ?_
  intro j a ha
  obtain ⟨y,hy,est⟩ := (step j).near x hx
  exact est.trans (add_le_add_left (ha y hy) _)

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure]

include ν in
/-- One compact set controls the disagreement, another one controls the
submean inequalities and convergence. -/
theorem decreasing
    (op : IsOpen D) (ck : IsCompact K) (ch : IsClosed H) (cl : IsCompact L)
    (kh : K ⊆ interior H) (ld : L ⊆ D)
    (cu : UpperSemicontinuous u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (pu : CircleSubmeanOn D u)
    (cv : UpperSemicontinuous v) (bv : ∀ x, v x ∈ Icc (0:ℝ) 1) (pv : CircleSubmeanOn D v)
    (le : u ≤ v) (eq : ∀ x ∉ K, u x = v x) :
    ∃ f g : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ ContDiff ℝ ∞ (g j) ∧
        f j ≤ g j ∧ tsupport (g j - f j) ⊆ H ∧
        ContinuousPSHOn (interior L) (f j) ∧ ContinuousPSHOn (interior L) (g j)) ∧
      ∀ x ∈ L, (StrictAnti (fun j => f j x) ∧ Tendsto (fun j => f j x) atTop (𝓝 (u x))) ∧
        StrictAnti (fun j => g j x) ∧ Tendsto (fun j => g j x) atTop (𝓝 (v x)) := by
  let B (u : E → ℝ) := {h : E → ℝ // Continuous h ∧ ∀ x ∈ L, u x < h x}
  let ε (j : ℕ) := 1 / ((j : ℝ)+1)
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have make (j : ℕ) (P : B u × B v) :
      ∃ f g : E → ℝ, Step L (ε j) u f ∧ Step L (ε j) v g ∧
        f ≤ g ∧ tsupport (g-f) ⊆ H ∧ ∀ x ∈ L, f x < P.1.val x ∧ g x < P.2.val x := by
    obtain ⟨a,ha,cap⟩ := below_barrier cl cu P.1.property.1 P.1.property.2
    obtain ⟨b,hb,cap'⟩ := below_barrier cl cv P.2.property.1 P.2.property.2
    have hd := lt_min (lt_min ha hb) (show 0 < ε j from Nat.one_div_pos_of_nat)
    obtain ⟨f,g,s,t,ord,fit⟩ := simultaneous_step ν op ck ch cl kh ld cu.measurable bu pu
      cv.measurable bv pv le eq hd
    refine ⟨f,g,s.weaken (min_le_right _ _),t.weaken (min_le_right _ _),ord,fit,fun x hx => ?_⟩
    exact ⟨cap f (s.weaken ((min_le_left _ _).trans (min_le_left _ _))) x hx,
      cap' g (t.weaken ((min_le_left _ _).trans (min_le_right _ _))) x hx⟩
  choose f g sf sg ord fit bound using make
  let next (j : ℕ) (P : B u × B v) : B u × B v :=
    (⟨f j P,(sf j P).smooth.continuous,(sf j P).strict⟩,
      ⟨g j P,(sg j P).smooth.continuous,(sg j P).strict⟩)
  let start : B u × B v :=
    (⟨fun _ => 2,continuous_const,fun x _ => (bu x).2.trans_lt one_lt_two⟩,
      ⟨fun _ => 2,continuous_const,fun x _ => (bv x).2.trans_lt one_lt_two⟩)
  let P : ℕ → B u × B v := Nat.rec start next
  refine ⟨fun j => f j (P j),fun j => g j (P j),fun j =>
    ⟨(sf j (P j)).smooth,(sg j (P j)).smooth,ord j (P j),fit j (P j),
      (sf j (P j)).psh,(sg j (P j)).psh⟩,fun x hx => ?_⟩
  exact ⟨⟨strictAnti_nat_of_succ_lt fun j => (bound (j+1) (P (j+1)) x hx).1,
    limit cu small (fun j => sf j (P j)) hx⟩,
    strictAnti_nat_of_succ_lt fun j => (bound (j+1) (P (j+1)) x hx).2,
    limit cv small (fun j => sg j (P j)) hx⟩

end Kahler.PairSmoothing
