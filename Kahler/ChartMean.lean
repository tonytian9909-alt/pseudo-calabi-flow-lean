module

public import Kahler.MeanScale
import Kahler.ChartAreaUpper
import Kahler.ChartArea
import Kahler.MeanTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From intrinsic mean values to an estimate in a fixed chart

Keep the intrinsic volume in front of the pointwise value. Change
only the integration measure on the right. The integration ball is
contained in the chart with a factor two of room at every dyadic scale.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Metric

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {b : a.Potential} {B m C c : ℝ}

theorem LocalLogMean.in_chart (ext : a.LocalLogMean ν) (w : a.Partition)
    (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι)
    (B : ℝ) (hm : 0 < m) (hc : 0 < C) (hp : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : a.Potential, k.Smooth →
    (∃ ψ, b.Represents k ψ) → (∀ x, |b.ratio k x| ≤ B) →
    ∀ r, 0 < r → k.RicciLower (C/r) →
    ∀ (i : κ) (Ω : Set (ι → ℂ)), IsOpen Ω → Ω ⊆ (a.e i).source → ν Ω ≠ ⊤ →
    (∀ z ∈ Ω, 1 ≤ m * b.density i z ∧ b.density i z ≤ m) →
    ∀ y, {x | k.chartDistance y x / Real.sqrt r < 2} ⊆ a.e i '' Ω →
    ∀ j : ℕ, let d := fun x y => k.chartDistance x y / Real.sqrt r
      k.LogSubmean ((ν.restrict Ω).map (a.e i)) (a.e i '' Ω)
        {x | dyadicDistance d j y x < 1} y (2^j * (c/r))
        (dyadicVolume (k.probability ν) d j y) M := by
  let _ := conn
  obtain ⟨L,hl,upper⟩ := b.probability_le_area ν
  obtain ⟨T,ht,lower⟩ := b.area_le ν
  obtain ⟨N,np,mean⟩ := ext conn hn C c hc hp
  let F := L*m*Real.exp B
  let G := T*m*Real.exp B
  have fp : 0 < F := by unfold F; positivity
  have gp : 0 < G := by unfold G; positivity
  refine ⟨max 1 (N*F),le_max_left _ _,?_⟩
  rintro k smooth ⟨ψ,rep⟩ bound r hr ric i Ω ho src fin cap y sub j
  let μ := (ν.restrict Ω).map (a.e i)
  let U := a.e i '' Ω
  let _ : IsFiniteMeasure (ν.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr fin⟩
  have a1 := upper i Ω ho src fin m hm fun z hz => (cap z hz).2
  have a2 := lower i Ω ho src m hm fun z hz => (cap z hz).1
  have cmp (s) (hs : MeasurableSet s) (inc : s ⊆ U) :
      (k.probability ν).real s ≤ F * μ.real s := by
    have key := measureReal_exp_density_le (b.continuous_ratio k)
      (rep.probability_ratio w ν) (fun x => (abs_le.mp (bound x)).2) hs
    exact key.trans ((mul_le_mul_of_nonneg_right (a1 s hs inc) (Real.exp_pos B).le).trans_eq
      (by unfold F μ; ring))
  have rev (s) (hs : MeasurableSet s) : μ.real s ≤ G * (k.probability ν).real s := by
    have key := measureReal_exp_density_le (b.continuous_ratio k).neg
      (exp_density_inv (b.continuous_ratio k) (rep.probability_ratio w ν))
      (fun x => (neg_le_abs _).trans (bound x)) hs
    exact (a2 s hs).trans ((mul_le_mul_of_nonneg_left key (mul_pos ht hm).le).trans_eq
      (by unfold G; ring))
  let l := Real.sqrt 2 ^ j / Real.sqrt r
  let d := fun x y => k.chartDistance x y / Real.sqrt r
  have eq : (fun x y => l * k.chartDistance x y) = dyadicDistance d j := by
    funext x y
    unfold l dyadicDistance d
    ring
  have big : {x | dyadicDistance d j y x < 2} ⊆ U := by
    intro x hx
    apply sub
    have nn := div_nonneg (Chain.distance_nonneg k.step y x) (Real.sqrt_nonneg r)
    exact (le_mul_of_one_le_left nn (one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two))).trans_lt hx
  have curv : C/r ≤ C*l^2 := by
    unfold l
    rw [scale_id hr]
    exact le_mul_of_one_le_left (div_pos hc hr).le (one_le_pow₀ one_le_two)
  have est := mean k smooth _ l (div_pos hc hr) ric (by unfold l; positivity) curv y U
    ((a.e i).isOpen_image_of_subset_source ho src)
    (by simpa only [← eq] using big)
  let s := {x | dyadicDistance d j y x < 1}
  have ms : MeasurableSet s :=
    (isOpen_lt (continuous_const.mul
      ((k.continuous_chartDistance k.linked y).div_const (Real.sqrt r))) continuous_const).measurableSet
  have inc : s ⊆ U := fun x hx => big (show dyadicDistance d j y x < 2 from lt_trans hx one_lt_two)
  have est' : k.LogSubmean (k.probability ν) U s y (2^j * (c/r))
      (dyadicVolume (k.probability ν) d j y) N := by
    dsimp only at est
    rw [show c*l^2 = _ from scale_id hr j c] at est
    have e : {x | l * k.chartDistance y x < 1} = s := by
      ext x
      exact (congrArg (fun t => t < 1) (congrFun (congrFun eq y) x)).to_iff
    rw [e] at est
    exact est
  dsimp only
  intro v twice upperV
  obtain ⟨int,bd⟩ := est' v twice upperV
  obtain ⟨int',trans⟩ := integral_local_transfer fp gp cmp rev ms inc
    (fun x => (Real.exp_pos (-v x)).le) int
  refine ⟨int',bd.trans ((mul_le_mul_of_nonneg_left trans np.le).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun x => (Real.exp_pos _).le)

end Kahler.ComplexCover
