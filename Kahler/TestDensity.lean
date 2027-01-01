module

public import Kahler.LinearizedTest
public import Kahler.CoverSmoothing
import Kahler.Centering
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.NormNum

/-! # Uniform approximation by fourth-order tests on a compact cover

Chart bumps separate distinct points at the full regularity of the
transition maps. Stone–Weierstrass yields uniform approximation.
Subtracting the mean of the error preserves the prescribed integral
and costs at most a factor of two in the uniform error.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] (a : ComplexCover ι κ X)

theorem continuous_test4 (g : a.Test4) : Continuous g.val :=
  a.continuous_test (fun i => (g.property i).of_le (by norm_num))

/-- The fourth-order test space as a real algebra of continuous functions. -/
def test4Algebra : Subalgebra ℝ C(X, ℝ) where
  carrier := {g | (g : X → ℝ) ∈ a.Test4}
  zero_mem' _ := contDiffOn_const
  one_mem' _ := contDiffOn_const
  add_mem' hf hg i := (hf i).add (hg i)
  mul_mem' hf hg i := (hf i).mul (hg i)
  algebraMap_mem' _ _ := contDiffOn_const

theorem test4_separates : a.test4Algebra.SeparatesPoints := by
  intro x y hxy
  have d := dist_pos.mpr hxy.symm
  obtain ⟨f, hf, hp, _, supp⟩ := a.exists_chart_bump le_rfl (half_pos d) x
  have vanish : f y = 0 := by_contra fun h => (half_lt_self d).not_ge (supp y h)
  exact ⟨f, ⟨⟨f, a.continuous_test4 ⟨f,hf⟩⟩, hf, rfl⟩, vanish.symm ▸ hp.ne'⟩

variable [CompactSpace X]

theorem approximate_test4 {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : a.Test4, ∀ x, |g.val x - f x| ≤ ε := by
  obtain ⟨g, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    a.test4Algebra a.test4_separates f hf ε he
  exact ⟨⟨g.val, g.property⟩, fun x => by simpa only [Real.norm_eq_abs] using (h x).le⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Preserve any prescribed mean, with no smoothness assumption on the measure. -/
theorem approximate_preserving_mean {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : a.Test4, (∫ x, g.val x ∂μ) = (∫ x, f x ∂μ) ∧ ∀ x, |g.val x - f x| ≤ ε := by
  obtain ⟨z, near⟩ := a.approximate_test4 hf (half_pos he)
  have iz := (a.continuous_test4 z).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have fi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let c := ∫ x, z.val x - f x ∂μ
  refine ⟨⟨fun x => z.val x - c, fun i => (z.property i).sub contDiffOn_const⟩, ?_, ?_⟩
  · change (∫ x, z.val x - c ∂μ) = _
    rw [integral_sub iz (integrable_const c)]
    simp only [c, integral_const, probReal_univ, one_smul, integral_sub iz fi, sub_sub_cancel]
  intro x
  change |z.val x - c - f x| ≤ ε
  rw [sub_right_comm]
  apply deviation_le_oscillation_of_integrable (f := fun y => z.val y - f y) (iz.sub fi)
  intro y w
  exact (abs_sub _ _).trans ((add_le_add (near y) (near w)).trans_eq (add_halves ε))

theorem approximate_centered {f : X → ℝ} (hf : Continuous f)
    (mean : (∫ x, f x ∂μ) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ g : a.Test4, (∫ x, g.val x ∂μ) = 0 ∧ ∀ x, |g.val x - f x| ≤ ε := by
  obtain ⟨g, eq, h⟩ := a.approximate_preserving_mean μ hf he
  exact ⟨g, eq.trans mean, h⟩

end Kahler.ComplexCover
