module

public import Kahler.Pluripotential.Plurisubharmonic
import Mathlib.Tactic.Linarith

/-! # Compact approximation of continuous plurisubharmonic functions

Each comparison uses a single approximant on the image of the closed
disc. Its error is paid once on the boundary and once at the test point.
-/
@[expose] public section
namespace Kahler
open Set Metric InnerProductSpace

theorem ContinuousPSHOn.of_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {u : E → ℝ} (cont : ContinuousOn u U)
    (approx : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ f : E → ℝ, ContinuousPSHOn K f ∧ ∀ x ∈ K, |f x - u x| ≤ ε) :
    ContinuousPSHOn U u := by
  refine ⟨cont, ?_⟩
  intro x v hv r hr inside h ch harm edge t ht
  let line (z : ℂ) := x + z • v
  let K := line '' closedBall (0 : ℂ) r
  have compact : IsCompact K := (isCompact_closedBall _ _).image
    (continuous_const.add (continuous_id.smul continuous_const))
  have sub : K ⊆ U := image_subset_iff.mpr inside
  have mem : ∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ K :=
    fun _ hz => mem_image_of_mem line hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, p, close⟩ := approx K compact sub (ε / 2) (half_pos hε)
  have bound : ∀ z ∈ sphere (0 : ℂ) r, f (x + z • v) ≤ h z + ε / 2 := by
    intro z hz
    linarith only [(abs_le.mp (close _ (mem z (sphere_subset_closedBall hz)))).2, edge z hz]
  have cmp : f (x + t • v) ≤ h t + ε / 2 :=
    p.compare x v hv r hr mem (fun z => h z + ε / 2) (ch.add continuousOn_const)
      (harm.add (harmonicOnNhd_const _)) bound t ht
  linarith only [cmp, (abs_le.mp (close _ (mem t (ball_subset_closedBall ht)))).1]

end Kahler
