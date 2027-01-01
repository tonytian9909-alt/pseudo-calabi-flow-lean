module

public import PCF.Dissipation.VelocityEnergy
public import PCF.Flow.Inputs

/-! # Transport of normalized velocity under a fixed automorphism

The background term in the potential action is independent of time.
Taking a one-sided derivative at the initial instant identifies the
velocities without a separate transformation law for the pressure.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set

variable {G H X : Type*} [Group G] [MulAction G H] [TopologicalSpace X]
  {m : Model H X} {base : H}

/-- The two solutions can live on any common interval with unique
derivatives at the chosen instant, including its left endpoint. -/
theorem speed_pullback (change : ChangeGeometry G m base) (g : G)
    {φ : ℝ → H} {I : Set ℝ} (sol : m.Solution φ I)
    (pull : m.Solution (fun r => g • φ r) I) {t : ℝ} (ht : t ∈ I)
    (hu : UniqueDiffWithinAt ℝ I t) (x : X) :
    speed m (g • φ t) x = speed m (φ t) (change.pre g x) := by
  have left := pull.2 t ht x
  have right := (sol.2 t ht (change.pre g x)).const_add (m.potential (g • base) x)
  have eq : (fun r => m.potential (g • φ r) x) =
      fun r => m.potential (g • base) x + m.potential (φ r) (change.pre g x) :=
    funext fun r => change.potential g (φ r) x
  rw [eq] at left
  exact (left.derivWithin hu).symm.trans (right.derivWithin hu)

/-- Start at the transformed state and pull back by the inverse. No
surjectivity assumption on the spatial map is needed. -/
theorem speed_transport [PseudoMetricSpace H] (act : ActionLaws G m)
    (change : ChangeInputs G m base)
    (exists_sol : ∀ h, ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0)) :
    ∀ h, ∀ g : G, ∀ x, ∃ y, speed m h x = speed m (g • h) y := by
  intro h g x
  obtain ⟨φ, init, sol⟩ := exists_sol (g • h)
  refine ⟨change.pre g⁻¹ x, ?_⟩
  simpa only [init, inv_smul_smul] using
    speed_pullback change.toChangeGeometry g⁻¹ sol (act.pull g⁻¹ φ sol)
      self_mem_Ici (uniqueDiffWithinAt_Ici 0) x

end PCF.Flow.ParabolicTheory
