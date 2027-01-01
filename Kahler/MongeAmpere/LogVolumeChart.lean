module

public import Kahler.ExteriorPullback
public import Kahler.ProjectedHessian
import Mathlib.Tactic.FinCases

/-! # The real volume equation in a holomorphic chart

The test on the real model sees only J, a smooth function and the
background two-form. It does not use coordinates or a preferred volume.
The identification with complex coordinates is local at the test point.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open Matrix ComplexHessian Filter
open PotentialChart (complexify)
open scoped ComplexOrder Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The positive perturbation has the prescribed logarithmic volume ratio. -/
def IsRealVolumeSolution (n : ℕ) (J : E → E →L[ℝ] E) (u : E → ℝ) (x : E)
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) : Prop :=
  ∃ Ω : E [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ v w, Ω ![v,w] = ω ![v,w] + projectedDDc J u x v w) ∧
    (∀ v, v ≠ 0 → 0 < Ω ![v, J x v]) ∧
    exteriorTwo Ω ^ n = Real.exp r • exteriorTwo ω ^ n

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  {J : E → E →L[ℝ] E} {u : E → ℝ} {x : E} {f : (ι → ℂ) → ℝ}
  {ω : E [⋀^Fin 2]→L[ℝ] ℝ}

/-- Equivalence including admissibility, for arbitrary real-coordinate norms. -/
theorem isRealVolumeSolution_iff (e : E ≃L[ℝ] (ι → ℂ))
    (hJ : ∀ᶠ y in 𝓝 x, ∀ v, e (J y v) = Complex.I • e v)
    (hu : u =ᶠ[𝓝 x] f ∘ e) (hf : ContDiffAt ℝ 2 f (e x))
    (hω : ∀ v w, ω ![v,w] = fundamental A ![e v,e w]) (hA : A.PosDef) (r : ℝ) :
    IsRealVolumeSolution (Fintype.card ι) J u x ω r ↔
      (A + gram X Y (complexify f) (e x)).PosDef ∧
      (A + gram X Y (complexify f) (e x)).det = (Real.exp r : ℂ) * A.det := by
  let B := A + gram X Y (complexify f) (e x)
  have add : ∀ v w, fundamental B ![e v,e w] = ω ![v,w] + projectedDDc J u x v w :=
    fun v w => by rw [hω]; exact fundamental_add_gram_eq_projected e hJ hu hf A v w
  have pos : B.PosDef ↔ ∀ v, v ≠ 0 → 0 < ω ![v,J x v] + projectedDDc J u x v (J x v) := by
    simp only [hω]
    exact posDef_add_gram_iff_projected_pos e hJ hu hf hA.isHermitian
  constructor
  · rintro ⟨Ω,eq,p,vol⟩
    have hb := pos.mpr (fun v hv => (eq v (J x v)) ▸ p v hv)
    have g : ∀ v w, Ω ![v,w] = fundamental B ![e v,e w] :=
      fun v w => (eq v w).trans (add v w).symm
    exact ⟨hb, (fundamental_power_eq_iff_det hA.posSemidef hb.posSemidef _).mp
      ((exteriorTwo_ratio_iff e hω g _ _).mp vol)⟩
  · rintro ⟨hb,det⟩
    let Ω := (fundamental B).compContinuousLinearMap e.toContinuousLinearMap
    have g : ∀ v w, Ω ![v,w] = fundamental B ![e v,e w] := by
      intro v w
      change fundamental B (e ∘ ![v,w]) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    refine ⟨Ω, fun v w => (g v w).trans (add v w), ?_,
      (exteriorTwo_ratio_iff e hω g _ _).mpr
        ((fundamental_power_eq_iff_det hA.posSemidef hb.posSemidef _).mpr det)⟩
    intro v hv
    rw [g, add]
    exact pos.mp hb v hv

end Kahler.ComplexCoordinates
