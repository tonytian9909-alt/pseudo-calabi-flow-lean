module

public import PCF.CkAlphaEstimate.CoordinateChange
public import Kahler.TimeDerivatives

/-! # Mixed derivatives of the transformed pseudo-Calabi velocity

At each time order transfer the spatial regularity of the strong
derivatives through the same transformed pressure equation. For each
fixed displacement both actions are bounded linear maps. Derivatives
of those actions in operator norm are never taken.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Poisson.CoordinateChange
open Kahler Set Function Filter
open scoped ContDiff Topology

variable {E F Y W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : Poisson E Y} {ι : E →L[ℝ] F} {H : E → F}
  [CompleteSpace E] [CompleteSpace Y] [CompleteSpace W]
  (R : P.CoordinateChange ι H W) {u : ℝ → E} {s : Set ℝ} [CompactSpace s]

theorem velocity_deriv (hs : UniqueDiffOn ℝ s) (adm : MapsTo u s P.U)
    (smooth : ContDiffOn ℝ ∞ (P.evolution ι H).velocity P.U) {m : ℕ} (du : ContDiffOn ℝ m u s)
    (reg : ∀ j ≤ m, SmoothPathAt
      (fun b t => R.act b (iteratedDerivWithin j u s t)) s 0) :
    SmoothPathAt (fun b t => R.weak b
      (iteratedDerivWithin m ((P.evolution ι H).velocity ∘ u) s t)) s 0 := by
  let z := fun b t => (b,R.act b (u t))
  have into (b : W) : MapsTo (z b) s R.family.U :=
    fun _ ht => (R.mem_act _ _).mpr (adm ht)
  have dact (b : W) : ContDiffOn ℝ m (fun t => R.act b (u t)) s :=
    (R.act b).contDiff.comp_contDiffOn du
  have jets (j : ℕ) (hj : j ≤ m) :
      SmoothPathAt (fun b => iteratedDerivWithin j (z b) s) s 0 := by
    have dj : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
    refine SmoothPathAt.prod_deriv (z := fun b _ => b) (w := fun b t => R.act b (u t)) hs
      (fun _ => contDiffOn_const) (fun b => (dact b).of_le dj)
      (.parameter_deriv j) ((reg j hj).congr ?_)
    refine Eventually.of_forall fun b t ht => ?_
    have e := (R.act b).toContinuousLinearMap.iteratedFDerivWithin_comp_left (du t ht) hs ht dj
    exact (DFunLike.congr_fun e (fun _ => 1)).symm
  have mixed := SmoothPathAt.comp_deriv (V := R.transformed) (z := z)
    hs R.family.op R.pullback.smooth (Eventually.of_forall into)
    (fun b => contDiffOn_const.prodMk (dact b)) jets
  refine mixed.congr (Eventually.of_forall fun b t ht => ?_)
  have eq : EqOn (R.transformed ∘ z b)
      (R.weak b ∘ ((P.evolution ι H).velocity ∘ u)) s :=
    fun _ hh => R.velocity _ _ (adm hh)
  refine (iteratedDerivWithin_congr (n := m) eq ht).trans ?_
  have v : ContDiffOn ℝ m ((P.evolution ι H).velocity ∘ u) s :=
    (smooth.of_le (by simp)).comp du adm
  have e := (R.weak b).iteratedFDerivWithin_comp_left (v t ht) hs ht le_rfl
  exact DFunLike.congr_fun e (fun _ => 1)

end PCF.ParabolicTheory.Poisson.CoordinateChange
