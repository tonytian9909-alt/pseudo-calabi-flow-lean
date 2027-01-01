module

public import Kahler.HolderSpaces.LittleGap
public import Kahler.HolderSpaces.LittlePullback
public import Kahler.ScalarPullback
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Equivalent coordinates on a little Hölder space -/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter
open scoped Topology NNReal

variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fix an exponent and allow equivalent norms on the space of scalars.
The evaluators are determined by the isomorphism. -/
structure Realization where
  β : ℝ
  pos : 0 < β
  lt : β < 1
  equiv : F ≃L[ℝ] Space β X ℝ

variable {X F} {β : ℝ}

namespace Realization

def canonical (X : Type*) [MetricSpace X] [CompactSpace X] (hb : 0 < β) (lt : β < 1) :
    Realization X (Space β X ℝ) := ⟨β,hb,lt,ContinuousLinearEquiv.refl ℝ _⟩

variable (r : Realization X F)

def ev (x : X) : F →L[ℝ] ℝ := (Little.ev x).comp r.equiv.toContinuousLinearMap

theorem sep (v w : F) (h : ∀ x, r.ev x v = r.ev x w) : v = w :=
  r.equiv.injective (Little.sep _ _ h)

@[simp] theorem ev_symm (x : X) (v : Space r.β X ℝ) :
    r.ev x (r.equiv.symm v) = Little.ev x v := by
  change Little.ev x (r.equiv (r.equiv.symm v)) = _
  rw [r.equiv.apply_symm_apply]

theorem represents {f : X → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) :
    ∃ v, ∀ x, r.ev x v = f x :=
  ⟨r.equiv.symm (ofLipschitz r.pos r.lt h),fun x => r.ev_symm x _⟩

theorem stable {σ : X ≃ X} {K : ℝ≥0} (h : LipschitzWith K σ) : StableUnder r.ev σ :=
  fun v => ⟨r.equiv.symm (pull r.pos h (r.equiv v)),fun x => r.ev_symm x _⟩

variable [CompactSpace X]

theorem continuous_ev : Continuous r.ev :=
  (Little.continuous_ev r.pos).clm_comp continuous_const

theorem continuous_pull {A : Type*} [TopologicalSpace A] {u v : A → F} {g : A → X → X}
    (hu : Continuous u) (hg : Continuous (fun z : A × X => g z.1 z.2))
    (hl : ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (g b))
    (eq : ∀ a x, r.ev x (v a) = r.ev (g a x) (u a)) : Continuous v := by
  have hv : Continuous (r.equiv ∘ v) :=
    Little.continuous_pull r.pos (r.equiv.continuous.comp hu) hg hl eq
  exact r.equiv.toHomeomorph.isInducing.continuous_iff.mpr hv

end Realization
end Kahler.Little
