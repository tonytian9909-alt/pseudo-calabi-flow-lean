module

public import PCF.ShortTime.Elliptic

/-! # Transport of a normalized Poisson problem

The action on potentials is jointly continuous in the parameter and
the vector. Only the transported coefficients and gauge need to depend
smoothly on the parameter. The projected target may transform by a
different linear equivalence.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Poisson
open Set Function
open scoped ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth dependence in the transformed coordinates, without requiring
operator-norm differentiability of the coordinate change. -/
structure Transport (P : Poisson E Y) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  act : W → E ≃L[ℝ] E
  project : W → Y ≃L[ℝ] Y
  zero : act 0 = ContinuousLinearEquiv.refl ℝ E
  unit : ∀ a, act a P.one = P.one
  strongCont : Continuous (fun z : W × E => act z.1 z.2)
  inverseCont : Continuous (fun z : W × E => (act z.1).symm z.2)
  smoothLap : ∀ z : W × E, (act z.1).symm z.2 ∈ P.U →
    ContDiffAt ℝ ∞ (fun q : W × E => (project q.1).toContinuousLinearMap.comp
      ((P.lap ((act q.1).symm q.2)).comp (act q.1).symm.toContinuousLinearMap)) z
  smoothRhs : ∀ z : W × E, (act z.1).symm z.2 ∈ P.U →
    ContDiffAt ℝ ∞ (fun q : W × E => project q.1 (P.rhs ((act q.1).symm q.2))) z
  smoothGauge : ∀ z : W × E, (act z.1).symm z.2 ∈ P.U → ∀ v : E,
    ContDiffAt ℝ ∞ (fun q : (W × E) × E =>
      P.gauge ((act q.1.1).symm q.1.2,(act q.1.1).symm q.2)) (z,v)

namespace Transport
variable {P : Poisson E Y} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (R : P.Transport W)

theorem symm_unit (a : W) : (R.act a).symm P.one = P.one :=
  (R.act a).symm_apply_eq.mpr (R.unit a).symm

/-- The normalized elliptic family in the new variables. Its algebraic
solvability properties follow from those of the original family. -/
def family : PoissonFamily (W × E) E Y where
  U := {z | (R.act z.1).symm z.2 ∈ P.U}
  op := P.op.preimage R.inverseCont
  one := P.one
  lap z := (R.project z.1).toContinuousLinearMap.comp
    ((P.lap ((R.act z.1).symm z.2)).comp (R.act z.1).symm.toContinuousLinearMap)
  rhs z := R.project z.1 (P.rhs ((R.act z.1).symm z.2))
  gauge q := P.gauge ((R.act q.1.1).symm q.1.2,(R.act q.1.1).symm q.2)
  constants z hz := by
    change R.project z.1 (P.lap _ ((R.act z.1).symm P.one)) = 0
    rw [R.symm_unit, P.constants _ hz, map_zero]
  kernel z hz v hv := by
    have eq : P.lap ((R.act z.1).symm z.2) ((R.act z.1).symm v) = 0 :=
      (R.project z.1).injective (hv.trans (map_zero _).symm)
    obtain ⟨c,hc⟩ := P.kernel _ hz _ eq
    refine ⟨c, (R.act z.1).symm.injective ?_⟩
    rw [hc, map_smul, R.symm_unit]
  onto z hz := (R.project z.1).surjective.comp
    ((P.onto _ hz).comp (R.act z.1).symm.surjective)
  shift z hz v c := by
    rw [map_add, map_smul, R.symm_unit, P.shift _ hz]
  smoothLap := R.smoothLap
  smoothRhs := R.smoothRhs
  smoothGauge := R.smoothGauge

theorem mem_act (a : W) (u : E) : (a,R.act a u) ∈ R.family.U ↔ u ∈ P.U := by
  change (R.act a).symm (R.act a u) ∈ P.U ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The first component changes in the projected space Y, whereas
the scalar normalization is invariant. -/
theorem residual (a : W) (u v : E) :
    R.family.residual ((a,R.act a u),R.act a v) =
      (R.project a (P.residual (u,v)).1,(P.residual (u,v)).2) := by
  simp only [PoissonFamily.residual, family, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_sub]

theorem pressure (a : W) (u : E) (h : u ∈ P.U) :
    R.family.pressure (a,R.act a u) = R.act a (P.pressure u) := by
  have ha := (R.mem_act a u).mpr h
  apply (R.family.solvable ha).unique (R.family.equation ha)
  rw [R.residual, P.equation h]
  exact Prod.ext (map_zero _) rfl

end Transport
end PCF.ParabolicTheory.Poisson
