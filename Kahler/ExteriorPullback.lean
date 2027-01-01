module

public import Kahler.TopPowerComparison
import Mathlib.Tactic.FinCases

/-! # Pullback of exterior powers across real chart identifications -/
@[expose] public section
noncomputable section
namespace Kahler
open Module

/-- Naturality of evaluation in every degree. -/
theorem evaluateForm_pull {R E V : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup V] [Module R V] {k : ℕ} (L : E →ₗ[R] V)
    (ω : ⋀[R]^k (Dual R V)) (v : Fin k → E) :
    evaluateForm (exteriorPower.map k L.dualMap ω) v = evaluateForm ω (L ∘ v) := by
  have h : ((exteriorPower.pairingDual R E k).flip (exteriorPower.ιMulti R k v)).comp
      (exteriorPower.map k L.dualMap) =
      (exteriorPower.pairingDual R V k).flip (exteriorPower.ιMulti R k (L ∘ v)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change evaluateForm (exteriorPower.map k L.dualMap (exteriorPower.ιMulti R k w)) v =
      evaluateForm (exteriorPower.ιMulti R k w) (L ∘ v)
    rw [exteriorPower.map_apply_ιMulti, evaluateForm, evaluateForm,
      exteriorPower.pairingDual_ιMulti_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
    rfl
  exact LinearMap.congr_fun h ω

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exteriorTwo_pull (e : E ≃L[ℝ] V)
    {σ : E [⋀^Fin 2]→L[ℝ] ℝ} {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v w, σ ![v,w] = ω ![e v,e w]) :
    ExteriorAlgebra.map e.toLinearEquiv.toLinearMap.dualMap (exteriorTwo ω) =
      exteriorTwo σ := by
  rw [exteriorTwo, ← exteriorPower.coe_map]
  apply exteriorTwo_eq_of_eval
  intro v w
  rw [evaluateForm_pull, evaluateForm_equiv, h]
  have eq : e.toLinearEquiv.toLinearMap ∘ ![v,w] = ![e v,e w] := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  rfl

/-- A ratio of powers is unchanged even under an orientation reversing
identification. The same pullback acts on both sides. -/
theorem exteriorTwo_ratio_iff (e : E ≃L[ℝ] V)
    {σ τ : E [⋀^Fin 2]→L[ℝ] ℝ} {ω η : V [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v w, σ ![v,w] = ω ![e v,e w]) (g : ∀ v w, τ ![v,w] = η ![e v,e w])
    (k : ℕ) (s : ℝ) :
    exteriorTwo τ ^ k = s • exteriorTwo σ ^ k ↔
      exteriorTwo η ^ k = s • exteriorTwo ω ^ k := by
  have inj := ExteriorAlgebra.map_injective (f := e.toLinearEquiv.toLinearMap.dualMap)
    ⟨e.symm.toLinearEquiv.toLinearMap.dualMap, by
      ext f v
      change f (e (e.symm v)) = f v
      rw [e.apply_symm_apply]⟩
  refine Iff.trans ?_ inj.eq_iff
  rw [map_pow, map_smul, map_pow, exteriorTwo_pull e h, exteriorTwo_pull e g]

end Kahler
