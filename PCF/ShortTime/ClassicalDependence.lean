module

public import PCF.ShortTime.SolutionFamily

/-! # Smooth dependence through a bounded initial-data map

The initial and solution norms can have different exponents. The path
and its weak velocity share one open initial ball and one Lipschitz
constant. The original uniqueness class is unchanged.
-/
@[expose] public section
namespace PCF.Flow
open Set Metric Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped ContDiff

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def InitialFamily (L : D →L[ℝ] E) (ι : E →L[ℝ] F)
    (solves : (ℝ → E) → Set ℝ → Prop) (a : D) (T : ℝ) : Prop :=
  ∃ (r C : ℝ) (p : D → TimePath T E) (q : D → TimePath T F),
    0 < r ∧ 0 ≤ C ∧ ContDiffOn ℝ ∞ p (ball a r) ∧ ContDiffOn ℝ ∞ q (ball a r) ∧
    (∀ b ∈ ball a r, read (p b) 0 = L b ∧ solves (read (p b)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ι (read (p b) s)) (read (q b) t) (Icc 0 T) t) ∧
      ∀ v, v 0 = L b → solves v (Icc 0 T) → EqOn (read (p b)) v (Icc 0 T)) ∧
    ∀ b ∈ ball a r, ∀ d ∈ ball a r,
      ‖p b - p d‖ + ‖q b - q d‖ ≤ C * ‖b - d‖

theorem initialFamily_of_solutionFamily (L : D →L[ℝ] E) {ι : E →L[ℝ] F}
    {solves : (ℝ → E) → Set ℝ → Prop} {a : D} {T : ℝ}
    (h : ParabolicTheory.SolutionFamily ι solves (L a) T) : InitialFamily L ι solves a T := by
  obtain ⟨r, C, p, q, hr, hc, cp, cq, sol, lip⟩ := h
  obtain ⟨δ, hd, inc⟩ := Metric.mem_nhds_iff.mp
    (L.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (L a) hr))
  have sub : MapsTo L (ball a δ) (ball (L a) r) := fun _ h => inc h
  refine ⟨δ, C * ‖L‖, p ∘ L, q ∘ L, hd, mul_nonneg hc (norm_nonneg _),
    cp.comp L.contDiff.contDiffOn sub, cq.comp L.contDiff.contDiffOn sub,
    fun b hb => sol _ (sub hb), fun b hb d hδ => ?_⟩
  rw [mul_assoc]
  exact (lip _ (sub hb) _ (sub hδ)).trans (mul_le_mul_of_nonneg_left
    (by rw [← map_sub]; exact L.le_opNorm _) hc)

end PCF.Flow
