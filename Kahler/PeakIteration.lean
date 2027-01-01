module

public import Kahler.ExtremalPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exponent selection and pointwise decay

Fix the growth, measure comparison and mean-value constants. The
decay constant then works for all metrics. For each metric we can
choose a single exponent for all poles, even if each pole has its
own chart, integration measure, potential and admissible class.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {A C D M L : ℝ}

/-- Equations (3.36)–(3.49) with the metric volume used consistently
in place of background volume. Only the exponent depends on H and v. -/
theorem PeakFamily.uniform_decay (ha : 0 ≤ A) (hc : 1 ≤ C)
    (hd : 2*A < D) (gap : 1 ≤ D-A) (hm : 1 ≤ M) (hl : 0 < L) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (ν : Measure X) [IsFiniteMeasure ν] (d : X → X → ℝ), DyadicGrowth ν d A C →
    ∀ H v : ℝ, 0 < v → ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧
    ∀ q, v ≤ dyadicVolume ν d 0 q → Measurable (d q) →
    ∀ (μ : Measure X) [IsFiniteMeasure μ], (∀ s, MeasurableSet s → μ.real s ≤ L * ν.real s) →
    ∀ φ U (S : Set (X → ℂ)) u, q ∈ U → (∀ f ∈ S, (fun x => f x ^ 4) ∈ S) →
    PointExtension μ φ q S H → PeakFamily μ ν d φ q U S D M u →
    ∀ y ∈ U, 0 ≤ d q y → (∀ x, d q y ≤ d q x + d y x) →
      peakWeight (u 0 b) φ (b/2) 0 y ≤
        B * Real.exp (-d q y) * peakWeight (u 0 b) φ (b/2) 0 q := by
  have pos := zero_lt_one.trans_le hc
  have mp := zero_lt_one.trans_le hm
  have dp : 0 < D := by linarith
  obtain ⟨K,hk,root⟩ := exists_root_bound (X := X) ha (by linarith : A < D) pos hl
  let P := D + 3/2 + Real.log M
  have pp : 0 ≤ P := by unfold P; linarith only [Real.log_nonneg hm,dp]
  let E := 1 + (P + Real.log K)/2 / (1 - (1/2 + A/(2*D)))
  refine ⟨C * Real.exp (2*(E-1)),by positivity,?_⟩
  intro ν _ d gr H v hv
  obtain ⟨b,hb,half,iter⟩ := poleEnergy_bound (H := H) gr ha hc hd hk pp hv
  refine ⟨b,hb,half,?_⟩
  intro q floor meas μ _ cmp φ U S u hq fourth ext fam
  let I j t := extremalMass μ φ q j t (u j t)
  let w j t := extremalDensity μ φ q j t (u j t)
  have small : poleEnergy P (I 0 b) (dyadicVolume ν d 0 q) ≤ E := by
    refine iter q floor I (fun j t ht ht' => (fam.minimum j t ht ht').pos) ?_
      (fun j => (fam.minimum j _ (by norm_num) le_rfl).terminal fourth ext)
    intro j t ht ht'
    have fine := fam.minimum (j+1) t ht ht'
    have coarse := fam.minimum j (t/2) (half_pos ht) ((half_lt_self ht).le.trans ht')
    obtain ⟨m,mom⟩ := fam.moments (j+1) t ht ht'
    obtain ⟨nn,int,one,pole⟩ := fine.normalized
    have mj : Measurable (dyadicDistance d (j+1) q) := measurable_const.mul meas
    obtain ⟨rt,bd⟩ := root μ ν d gr cmp _ _ mj _ _ nn int one mom
    exact ⟨m,coarse.compare fine rt bd, mom.energy nn int dp mp (gr.positive _ _)
      fine.pos pole (fam.mean _ _ ht ht' q hq)⟩
  have min := fam.minimum 0 b hb half
  obtain ⟨nn,int,_,pole⟩ := min.normalized
  obtain ⟨m,mom⟩ := fam.moments 0 b hb half
  have mvi := fam.mean 0 b hb half
  rw [show dyadicDistance d 0 q = d q by funext x; simp] at mom
  simp only [dyadicDistance_zero] at mvi
  intro y hy nonneg tri
  have decay : w 0 b y ≤ C * Real.exp (2*(E-1)) * Real.exp (-d q y) * w 0 b q :=
    mom.decay nn int dp mp pos.le gap gr min.pos pole (mvi q hq) small nonneg tri (mvi y hy)
  unfold w extremalDensity at decay
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right min.pos,scaledWeight_zero,
    scaledWeight_zero, ← mul_assoc] at decay
  exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp decay

end Kahler
