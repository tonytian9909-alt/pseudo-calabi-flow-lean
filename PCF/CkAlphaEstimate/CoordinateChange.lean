module

public import PCF.CkAlphaEstimate.SpatialParameter
public import PCF.ShortTime.PoissonTransport

/-! # Smooth conjugated coefficients give a smooth parabolic pullback

The nonlocal pressure transforms by uniqueness of the normalized Poisson
problem. Its parameter regularity follows from the same elliptic implicit
function theorem as at the original metric.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Poisson
open Set Function
open scoped ContDiff

variable {E F Y W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : Poisson E Y} {ι : E →L[ℝ] F} {H : E → F}

/-- Static changes of variables on the original spaces. A first derivative
of the pullback is only taken after passing to the weaker space. -/
structure CoordinateChange (P : Poisson E Y) (ι : E →L[ℝ] F) (H : E → F)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] extends P.Transport W where
  weak : W → F →L[ℝ] F
  weak_zero : ∀ f, weak 0 f = f
  weakCont : Continuous (fun z : W × F => weak z.1 z.2)
  compat : ∀ a u, ι (act a u) = weak a (ι u)
  density : ContDiffOn ℝ ∞ (fun z : W × E => weak z.1 (H ((act z.1).symm z.2)))
    toTransport.family.U
  generator : W → E →L[ℝ] W →L[ℝ] F
  coefficients : ContDiff ℝ ∞ generator
  deriv : ∀ a u, HasFDerivAt (fun b => weak b (ι u)) (generator a (act a u)) a

namespace CoordinateChange
variable (R : P.CoordinateChange ι H W)

theorem at_zero (v : E) : R.act 0 v = v := by rw [R.zero]; rfl

include R in
theorem smooth_log : ContDiffOn ℝ ∞ H P.U := by
  have z (u : E) (h : u ∈ P.U) : ((0 : W),u) ∈ R.family.U := by
    simpa only [R.at_zero] using (R.mem_act 0 u).mpr h
  refine (R.density.comp (contDiffOn_const.prodMk contDiffOn_id) (fun u h => z u h)).congr ?_
  intro u _
  simp only [comp_apply,id_eq,R.weak_zero,R.zero,ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply]

variable [CompleteSpace E] [CompleteSpace Y] [CompleteSpace W]

def transformed (z : W × E) :=
  R.weak z.1 (H ((R.act z.1).symm z.2)) - ι (R.family.pressure z)

omit [CompleteSpace E] [CompleteSpace Y] [CompleteSpace W] in
theorem velocity (a : W) (u : E) (h : u ∈ P.U) :
    R.transformed (a,R.act a u) = R.weak a ((P.evolution ι H).velocity u) := by
  change R.weak a (H ((R.act a).symm (R.act a u))) - ι (R.family.pressure (a,R.act a u)) =
    R.weak a (H u - ι (P.pressure u))
  rw [ContinuousLinearEquiv.symm_apply_apply, R.pressure a u h, R.compat, map_sub]

def pullback : (P.evolution ι H).Pullback W where
  act a := R.act a
  weak := R.weak
  zero := R.at_zero
  strongCont := R.strongCont
  weakCont := R.weakCont
  compat := R.compat
  Ω := R.family.U
  op := R.family.op
  domain u hu := by simpa only [R.at_zero] using (R.mem_act 0 u).mpr hu
  field := R.transformed
  drift z := R.generator z.1 z.2
  smooth := R.density.sub (ι.contDiff.comp_contDiffOn
    (fun z hz => (R.family.smooth_pressure hz).contDiffWithinAt))
  first := ((R.coefficients.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn
  identity u hu := by simpa only [R.at_zero, R.weak_zero] using R.velocity 0 u hu
  transform a u hu _ := R.velocity a u hu
  deriv a u _ _ := R.deriv a u

end CoordinateChange
end PCF.ParabolicTheory.Poisson
