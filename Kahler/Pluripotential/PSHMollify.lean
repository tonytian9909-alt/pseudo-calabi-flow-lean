module

public import Kahler.Pluripotential.PSHAddition
public import Kahler.Mollify
import Kahler.MollifyAverage
import Kahler.Pluripotential.PSHAverage

/-! # Local mollification of continuous plurisubharmonic functions

The kernel probability is supported on a compact ball of translations.
Only the values on the translated sets enter the average, so the
integrable extension can be chosen independently outside those sets.
-/

@[expose] public section
namespace Kahler.ContinuousPSHOn
open MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Harmonic comparison uses only values on the specified set. -/
theorem congr {U : Set E} {u v : E → ℝ} (p : ContinuousPSHOn U u)
    (eq : EqOn v u U) : ContinuousPSHOn U v := by
  refine ⟨p.cont.congr eq, ?_⟩
  intro x d hd r hr inside h ch hh edge t ht
  rw [eq (inside t (ball_subset_closedBall ht))]
  apply p.compare x d hd r hr inside h ch hh _ t ht
  intro z hz
  rw [← eq (inside z (sphere_subset_closedBall hz))]
  exact edge z hz

/-- A normalized bump preserves plurisubharmonicity on any compact
set with room for every translation in the kernel ball. -/
theorem mollify [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {U L : Set E} {u f : E → ℝ}
    (p : ContinuousPSHOn U u) (ck : IsCompact L) (b : ContDiffBump (0 : E))
    (hf : Integrable f ν)
    (room : ∀ x ∈ L, closedBall x b.rOut ⊆ U ∧ EqOn f u (closedBall x b.rOut)) :
    ContinuousPSHOn L (Mollify.smooth ν b f) := by
  obtain ⟨ρ, _, smooth⟩ := Mollify.exists_probability ν b
  let K := closedBall (0 : E) b.rOut
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (y : ↥K) (x : E) := u (x - y.val)
  have near (x : E) (y : ↥K) : x - y.val ∈ closedBall x b.rOut := by
    rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg]
    exact mem_closedBall_zero_iff.mp y.property
  have maps (y : ↥K) : MapsTo (fun x => x - y.val) L U :=
    fun x hx => (room x hx).1 (near x y)
  have joint : ContinuousOn (Function.uncurry F) (univ ×ˢ L) :=
    p.cont.comp' (f := fun q : ↥K × E => q.2 - q.1.val) (by fun_prop)
      (fun q hq => maps q.1 hq.2)
  refine (average (μ := ρ) ck joint (fun y => p.translate y.val (maps y))).congr ?_
  intro x hx
  rw [smooth f hf x]
  exact integral_congr_ae (ae_of_all _ fun y => (room x hx).2 (near x y))

end Kahler.ContinuousPSHOn
