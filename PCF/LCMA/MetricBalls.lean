module

public import PCF.LCMA.Metric
public import PCF.LCMA.Trace
public import Kahler.BallGeometry
public import Kahler.DistanceCutoff
import Kahler.CoverAubinCocycleSegment
import Kahler.ImplicitDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local estimates in the metric of the implicit step

The same solution of (2.7) is used for the cutoff, Poincaré inequality,
relative volumes and both trace bounds. The operator in the supersolution
inequality is that of the old metric throughout.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
  {b : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {d : Family H X} {p : H → b.SameClass} {F : ℝ} {δ : H → ℝ → X → X → ℝ}

def BallEstimates (d : Family H X) (p : H → b.SameClass)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (F : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z, ∀ k : a.Potential,
      k.Represents (p h).val (fun x => -r * b.ratio k x) →
      k.BallGeometry ν (fun s => {x | δ h r z x < s}) R r K

structure AuxiliaryBalls (d : Family H X) (p : H → b.SameClass)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (F : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop where
  continuous : ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z,
    Continuous (δ h r z)
  estimates : BallEstimates d p ν F δ
  realized : ∀ h, ∀ r, 0 < r → ∀ k : a.Potential,
    k.Represents (p h).val (fun x => -r * b.ratio k x) →
    Chain.Linked k.step ∧ δ h r = fun x y => k.chartDistance x y / Real.sqrt r

theorem AuxiliaryBalls.opened (balls : AuxiliaryBalls d p ν F δ) (h : H)
    (hf : ∀ x, |d.F h x| ≤ F) (r : ℝ) (hr : 0 < r) (hi : r ≤ 1) (z : X) (R : ℝ) :
    IsOpen {x | δ h r z x < R} :=
  isOpen_lt (balls.continuous h hf r hr hi z) continuous_const

variable [CompactSpace X] [Nonempty X] (w : a.Partition)
  (balls : AuxiliaryBalls d p ν F δ)
  (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
include w balls solve density

/-- Both conclusions hold for the same R, with constants fixed before
selecting the old metric, time, center or test. -/
theorem AuxiliaryBalls.bounds (R : ℝ) (hR : 1 ≤ R) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z,
      (b.probability ν).real {x | δ h r z x < R} ≤
        L * (b.probability ν).real {x | δ h r z x < 1} ∧
      ∀ v, a.Twice v → (∀ x, δ h r z x < 8*R → 0 < v x) →
        (∀ x, δ h r z x < 8*R →
          r * (Real.exp (b.ratio (p h).val x) * (p h).val.laplacian v x) ≤ v x) →
        ∃ m : ℝ, IntegrableOn (fun x => |Real.log (v x) - m|) {x | δ h r z x < R}
          (b.probability ν) ∧
          (∫ x in {y | δ h r z y < R}, |Real.log (v x) - m| ∂b.probability ν) ≤
            C * (b.probability ν).real {x | δ h r z x < R} := by
  obtain ⟨K,hK,geo⟩ := balls.estimates R hR
  obtain ⟨C,hC,cut⟩ := Potential.distance_cutoffs a
  let L := Potential.BallGeometry.cost (Fintype.card ι) F K C
  have kl : K ≤ L := Potential.BallGeometry.le_cost _ _ _ _
  have hl := hK.trans_le kl
  refine ⟨Real.exp F * K * Real.exp F,Potential.LocalGeometry.logCost F L,
    by positivity,Potential.LocalGeometry.logCost_nonneg F hl.le,?_⟩
  intro h hf r hr hi z
  obtain ⟨k,hk⟩ := solve h r hr hi
  obtain ⟨_,hu⟩ := (p h).property
  have key := hu.symm.diff hk.symm
  have ball := geo h hf r hr hi z k hk
  have fu : ∀ x, |b.ratio (p h).val x| ≤ F := by rw [density]; exact hf
  have fk := hk.implicit_density hr fu
  have meas (s : ℝ) := (balls.opened h hf r hr hi z s).measurableSet
  have mono {s t : ℝ} (hst : s ≤ t) :
      (k.probability ν).real {x | δ h r z x < s} ≤
      (k.probability ν).real {x | δ h r z x < t} :=
    measureReal_mono (fun _ hx => lt_of_lt_of_le hx hst)
  have growth := (mono (show 6*R ≤ 7*R by linarith)).trans ball.growth
  constructor
  · have out := measureReal_exp_density_le (b.continuous_ratio k).neg
      (exp_density_inv (b.continuous_ratio k) (key.probability_ratio w ν))
      (fun x => (neg_le_abs _).trans (fk x)) (meas R)
    have unit := measureReal_exp_density_le (b.continuous_ratio k)
      (key.probability_ratio w ν) (fun x => (abs_le.mp (fk x)).2) (meas 1)
    have bigger := (mono (show R ≤ 6*R by linarith)).trans
      (growth.trans (mul_le_mul_of_nonneg_left unit hK.le))
    exact (out.trans (mul_le_mul_of_nonneg_right bigger (Real.exp_pos _).le)).trans_eq (by ring)
  · intro v hv pos op
    have side : 6*R < 8*R := by linarith
    have nn : 0 ≤ F := (abs_nonneg _).trans (fk z)
    have size (x : X) : |-r * b.ratio k x| ≤ r * F := by
      rw [abs_mul, abs_neg, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (fk x) hr.le
    obtain ⟨link,eq⟩ := balls.realized h r hr k hk
    have sep : k.Separators (fun s => {x | δ h r z x < s}) (3*R) (7*R) r C := by
      rw [eq]
      exact fun d e _ lt _ => cut k link r hr z d e lt
    have localData := ball.localGeometry hC.le sep w hk hr hR nn hK.le size
      (fun _ _ h _ hx => lt_of_lt_of_le hx h) meas
    exact localData.log_deviation w hu key fu fk hr.le hl.le (meas R)
      (fun _ h => lt_trans h (by linarith : R < 3*R))
      (growth.trans (mul_le_mul kl (mono hR) measureReal_nonneg hl.le))
      hv (fun x hx => pos x (lt_trans hx side)) (fun x hx => op x (lt_trans hx side))

end PCF.LCMA
