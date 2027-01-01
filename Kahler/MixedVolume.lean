module

public import Kahler.NestedVolume
public import Kahler.CoverCutoff
public import Kahler.CoverProbability
import Kahler.CutoffTrace
import Kahler.MixedVolumeStep
import Kahler.MixedTraceBound
import Kahler.TraceVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local trace-volume control from bounded potentials and gradient cutoffs

A variant of the two cases of Tian–Zheng Claim 2.9 used in (4.20)
and (4.23). Interpolate the metric and halve the interpolation
parameter as the sets expand. This uses ordinary scalar Laplacians
throughout. The auxiliary time r is held fixed during the iteration.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory NestedVolume

def volumeCost (n : ℕ) (B K : ℝ) :=
  (1 + 2*B) * (1 + 32*K) * (2 * (n:ℝ)) * 2^n

def traceCost (n : ℕ) (B K : ℝ) :=
  (n : ℝ) * (time (volumeCost n B K) ^ n)⁻¹ * 2

theorem volumeCost_nonneg (n : ℕ) {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) :
    0 ≤ volumeCost n B K := by unfold volumeCost; positivity

theorem traceCost_nonneg (n : ℕ) {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) :
    0 ≤ traceCost n B K := by
  have ht := (time_range (volumeCost_nonneg n hb hk)).1
  unfold traceCost
  positivity

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k u : a.Potential} {φ ξ : X → ℝ}
  {J S : Set X} {r B K R : ℝ} {D : ℝ → Set X}

theorem ScaledCutoff.mono (c : k.ScaledCutoff J S r K ξ) {L : ℝ} (h : K ≤ L) :
    k.ScaledCutoff J S r L ξ :=
  { c with gradient := fun x hx => (c.gradient x hx).trans h }

/-- Smooth separators with the gradient bound for a transition of
width e − d in the rescaled distance. -/
def Separators (k : a.Potential) (D : ℝ → Set X) (a₀ b₀ r K : ℝ) : Prop :=
  ∀ d e : ℝ, a₀ ≤ d → d < e → e ≤ b₀ →
    ∃ ξ, k.ScaledCutoff (D d) (D e) r (K / (e-d)^2) ξ

theorem Separators.nested (cut : k.Separators D R (R+1) r K)
    (hk : 0 ≤ K) (i : ℕ) :
    ∃ ξ, k.ScaledCutoff (D (radius R i)) (D (radius R (i+1))) r (16*K*2^i) ξ := by
  obtain ⟨lt,ge⟩ := gap R i
  obtain ⟨ξ,c⟩ := cut _ _ (inside R i).1 lt (inside R (i+1)).2.le
  refine ⟨ξ,c.mono ((div_le_iff₀ (pow_pos (sub_pos.mpr lt) 2)).mpr ?_)⟩
  have le := mul_le_mul_of_nonneg_left ge hk
  rw [mul_one] at le
  exact le.trans_eq (by ring)

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : k.Represents u φ) (hr : 0 < r) (hb : 0 ≤ B) (hk : 0 ≤ K)
  (bound : ∀ x, |φ x| ≤ r * B)
include w h hr hb hk bound

theorem Represents.volume_step (i : ℕ) (c : k.ScaledCutoff J S r (16*K*2^i) ξ)
    (hj : MeasurableSet J) (hs : MeasurableSet S)
    {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 1/2) :
    ((k.segment u t).probability ν).real J ≤ (k.probability ν).real J +
      t * (volumeCost (Fintype.card ι) B K * 2^i) *
        ((k.segment u (t/2)).probability ν).real S := by
  have rep := h.segment (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.le,by linarith⟩)
  have mid := h.segment (show t/2 ∈ Icc (0 : ℝ) 1 from ⟨by positivity,by linarith⟩)
  have mass := rep.volume_compare w ν mid hs (k.mixed_volume_half u ht ht₂)
  have tr := trace_integral_of_le ν k _ hs (k.trace_segment_le u ht.le ht₂)
  have avg := h.cutoff_trace w ν hr hb bound c hj hs (k.segment u t)
  have step := rep.local_volume_le w ν hj (k.mixed_volume_le u ht ht₂)
  have gain : (1:ℝ) + 2 * (16*K*2^i) ≤ (1 + 32*K)*2^i := by
    linarith only [one_le_pow₀ (n := i) (one_le_two : (1:ℝ) ≤ 2)]
  refine step.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (avg.trans
    (mul_le_mul_of_nonneg_left (tr.trans
      (mul_le_mul_of_nonneg_left mass (by positivity))) (by positivity))) ht.le).trans ?_
  unfold volumeCost
  convert mul_le_mul_of_nonneg_left gain (show 0 ≤ t * (1+2*B) * (2 * (Fintype.card ι:ℝ)) *
    2^Fintype.card ι * ((k.segment u (t/2)).probability ν).real S by positivity) using 1 <;> ring

/-- The intermediate volume is controlled by the original volume on
the slightly larger set. The parameter is independent of the sets,
their masses, the metrics and the time scale. -/
theorem Represents.segment_mass (cut : k.Separators D R (R+1) r K)
    (mono : Monotone D) (meas : ∀ d, MeasurableSet (D d)) :
    ((k.segment u (time (volumeCost (Fintype.card ι) B K))).probability ν).real (D R) ≤
      2 * (k.probability ν).real (D (R+1)) := by
  apply NestedVolume.bound R (volumeCost_nonneg (Fintype.card ι) hb hk)
    (fun t d => ((k.segment u t).probability ν).real (D d))
    (fun _ _ _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  intro i t ht ht₂
  obtain ⟨ξ,cutoff⟩ := cut.nested hk i
  exact (h.volume_step w ν hr hb hk bound i cutoff (meas _) (meas _) ht ht₂).trans
    (add_le_add (measureReal_mono (mono (inside R i).2.le)) le_rfl)

/-- The trace trᵤ k is integrated with the u-probability. No density
bound on u relative to k is required. -/
theorem Represents.mixed_trace (cut : k.Separators D R (R+1) r K)
    (mono : Monotone D) (meas : ∀ d, MeasurableSet (D d)) :
    (∫ x in D R, Wedge.trace (k.frame u x).w ∂u.probability ν) ≤
      traceCost (Fintype.card ι) B K * (k.probability ν).real (D (R+1)) := by
  obtain ⟨ht,ht₂⟩ := time_range (volumeCost_nonneg (Fintype.card ι) hb hk)
  have mid := h.segment ⟨ht.le,ht₂.trans (by norm_num)⟩
  have trace := h.local_trace_le w ν mid (meas R) (k.mixed_trace_bound u ht ht₂)
  unfold traceCost
  rw [mul_assoc]
  exact trace.trans (mul_le_mul_of_nonneg_left (h.segment_mass w ν hr hb hk bound cut mono meas)
    (by positivity))

end Kahler.ComplexCover.Potential
