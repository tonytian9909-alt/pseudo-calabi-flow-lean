module

public import PCF.Properness.OrbitSelection
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Properness under an equivariant change of variables

Only the distances from the base and the energies need to agree.
Neither closed orbits nor the existence of closest representatives is used.
-/
@[expose] public section
namespace PCF.Estimates

variable {G G' X Y : Type*} [Group G] [Group G']
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [MulAction G' Y]
  (σ : G ≃* G') (e : X ≃ Y) {o : X} {o' : Y}
  (eqv : ∀ g x, e (g • x) = σ g • e x)
  (radius : ∀ x, dist o' (e x) = dist o x)

include σ eqv radius in
theorem orbitDist_equiv (x : X) : orbitDist G' o' (e x) = orbitDist G o x := by
  unfold orbitDist
  rw [← σ.toEquiv.iInf_comp]
  exact iInf_congr fun g => (congrArg (dist o') (eqv g x).symm).trans (radius _)

/-- An arbitrary change of state variables preserving the two scalar
functions used by sequential properness. -/
theorem properModulo_iff_of_orbit {M : X → ℝ} {N : Y → ℝ}
    (orbit : ∀ x, orbitDist G' o' (e x) = orbitDist G o x)
    (energy : ∀ x, N (e x) = M x) :
    ProperModulo G' o' N ↔ ProperModulo G o M := by
  constructor
  · rintro ⟨⟨B,lo⟩,proper⟩
    refine ⟨⟨B,fun x => (lo (e x)).trans_eq (energy x)⟩,fun f hf => ?_⟩
    simpa only [Function.comp_apply,energy] using
      proper (e ∘ f) (by simpa only [Function.comp_apply,orbit] using hf)
  · rintro ⟨⟨B,lo⟩,proper⟩
    refine ⟨⟨B,fun y => ?_⟩,fun f hf => ?_⟩
    · simpa only [← energy,e.apply_symm_apply] using lo (e.symm y)
    · simpa only [Function.comp_apply,← energy,e.apply_symm_apply] using
        proper (e.symm ∘ f) (by
          simpa only [Function.comp_apply,← orbit,e.apply_symm_apply] using hf)

end PCF.Estimates
