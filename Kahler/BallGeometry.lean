module

public import Kahler.MixedVolume
public import Kahler.LocalLog
import Kahler.TraceVolume
import Kahler.TraceOrder
import Kahler.CutoffTrace
import Kahler.CoverJacobianBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From estimates on one metric to the two-metric local geometry

The input estimates use only k. Local volume comparison at radius
7R leaves room for an iteration from radius 6R to 6R+1. No lower
bound on the volume of a unit ball is used in this argument.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {k u : a.Potential} {φ : X → ℝ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {r R K B : ℝ} {D : ℝ → Set X}

structure BallGeometry (k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (D : ℝ → Set X) (R r K : ℝ) : Prop where
  growth : (k.probability ν).real (D (7*R)) ≤ K * (k.probability ν).real (D 1)
  poincare : ∀ g, a.Twice g → ∃ m : ℝ, (∫ x in D R, |g x - m| ∂k.probability ν) ≤
    K * (Real.sqrt r * ∫ x in D (3*R), k.length g x ∂k.probability ν)

namespace BallGeometry

/-- K controls growth and Poincaré, C controls the squared gradient
of separators of unit width. They enter with different powers. -/
def cost (n : ℕ) (B K C : ℝ) : ℝ :=
  max (max K C) (max (traceCost n B C * K) ((1 + 2*B) * (1 + 2*C) * n))

theorem le_cost (n : ℕ) (B K C : ℝ) : K ≤ cost n B K C :=
  (le_max_left _ _).trans (le_max_left _ _)

variable [CompactSpace X] [Nonempty X]

theorem localGeometry {C : ℝ} (ball : k.BallGeometry ν D R r K)
    (hc : 0 ≤ C) (split : k.Separators D (3*R) (7*R) r C)
    (w : a.Partition) (h : k.Represents u φ) (hr : 0 < r) (hR : 1 ≤ R) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (bound : ∀ x, |φ x| ≤ r * B)
    (mono : Monotone D) (meas : ∀ d, MeasurableSet (D d)) :
    u.LocalGeometry k ν (D R) (D (3*R)) (D (6*R)) r (cost (Fintype.card ι) B K C) := by
  have le := le_cost (Fintype.card ι) B K C
  have cle : C ≤ cost (Fintype.card ι) B K C :=
    (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨ξ,c⟩ := split (3*R) (6*R) le_rfl (by linarith) (by linarith)
  have cut : k.ScaledCutoff (D (3*R)) (D (6*R)) r C ξ :=
    c.mono (div_le_self hc (one_le_pow₀ (by linarith)))
  refine ⟨meas _,meas _,⟨ξ,cut.mono cle⟩,?_,?_,?_⟩
  · have sep : k.Separators D (6*R) (6*R+1) r C :=
      fun d e hd lt he => split d e (by linarith) lt (by linarith)
    have vol : (k.probability ν).real (D (6*R+1)) ≤ K * (k.probability ν).real (D (6*R)) :=
      (measureReal_mono (mono (by linarith : 6*R+1 ≤ 7*R))).trans
        (ball.growth.trans (mul_le_mul_of_nonneg_left
          (measureReal_mono (mono (by linarith : 1 ≤ 6*R))) hk))
    refine (h.mixed_trace w ν hr hb hc bound sep mono meas).trans
      ((mul_le_mul_of_nonneg_left vol (traceCost_nonneg _ hb hc)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      measureReal_nonneg
  · have tr := trace_integral_of_le ν k k (meas (6*R)) (L := Fintype.card ι)
      (fun x => by rw [← k.frame_T_re k, k.frame_T_self])
    refine (h.cutoff_trace w ν hr hb bound cut (meas _) (meas _) k).trans
      ((mul_le_mul_of_nonneg_left tr (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      measureReal_nonneg
  · intro g hg
    obtain ⟨m,hm⟩ := ball.poincare g hg
    exact ⟨m,hm.trans (mul_le_mul_of_nonneg_right le (mul_nonneg (Real.sqrt_nonneg _)
      (integral_nonneg (k.length_nonneg _))))⟩

end BallGeometry
end Kahler.ComplexCover.Potential
