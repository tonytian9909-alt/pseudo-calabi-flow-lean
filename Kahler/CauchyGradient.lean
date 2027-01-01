module

public import Kahler.EuclideanSchauder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # Joint continuity of the spatial gradient

A common compact support provides a fixed point where the spatial
gradient vanishes for the whole time interval. Integrate the jointly
continuous Hessian along segments from this point.
-/

@[expose] public section
namespace Kahler.Schauder
open Set Function Filter AffineMap MeasureTheory
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Joint continuity follows from joint continuity of the spatial derivative
and continuity at one fixed spatial point. The parameter can include endpoints. -/
theorem continuousOn_of_spatial_derivative {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set T} {u : T → W → E} {a : W}
    (base : ContinuousOn (fun t => u t a) I)
    (diff : ∀ t ∈ I, Differentiable ℝ (u t))
    (joint : ContinuousOn (fun z : T × W => fderiv ℝ (u z.1) z.2) (I ×ˢ univ)) :
    ContinuousOn (uncurry u) (I ×ˢ univ) := by
  let D := I ×ˢ (univ : Set W)
  let F (z : ↥D) (s : ℝ) :=
    fderiv ℝ (u z.val.1) (lineMap a z.val.2 s) (z.val.2 - a)
  have path : Continuous (fun w : ↥D × ℝ => (w.1.val.1, lineMap a w.1.val.2 w.2)) := by
    simp only [lineMap_apply_module']
    fun_prop
  have cf : Continuous (uncurry F) :=
    (joint.comp_continuous path (fun w => ⟨w.1.property.1, mem_univ _⟩)).clm_apply
      ((continuous_fst.subtypeVal.snd).sub continuous_const)
  have const : Continuous (fun z : ↥D => u z.val.1 a) :=
    base.comp_continuous continuous_subtypeVal.fst (fun z => z.property.1)
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) cf 0 1).add const).congr fun z => ?_
  have der (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => u z.val.1 (lineMap a z.val.2 r)) (F z s) s :=
    (diff _ z.property.1 _).hasFDerivAt.comp_hasDerivAt s hasDerivAt_lineMap
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((cf.uncurry_left z).intervalIntegrable _ _)
  rw [lineMap_apply_one, lineMap_apply_zero] at eq
  change (∫ s in (0:ℝ)..1, F z s) + u z.val.1 a = u z.val.1 z.val.2
  rw [eq, sub_add_cancel]

/-- A spatial gradient with values in the continuous dual, including
the initial and final times. No regularity of time derivatives is needed. -/
theorem Cauchy.continuous_gradient {A : W → Hess W →L[ℝ] ℝ} {v f : ℝ → W → ℝ}
    (p : Cauchy A v f) :
    ContinuousOn (fun z : ℝ × W => fderiv ℝ (v z.1) z.2) (Icc 0 1 ×ˢ univ) := by
  rcases subsingleton_or_nontrivial W with h | h
  · refine (continuousOn_const (c := (0 : W →L[ℝ] ℝ))).congr fun z _ => ?_
    ext x
    rw [h.elim x 0, map_zero, map_zero]
  obtain ⟨K,hK,out⟩ := p.compact
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K := by
    by_contra! all
    exact NormedSpace.unbounded_univ ℝ W (hK.isBounded.subset (fun x _ => all x))
  have zero (t) (ht : t ∈ Icc (0:ℝ) 1) : fderiv ℝ (v t) a = 0 := by
    have near : v t =ᶠ[𝓝 a] (0 : W → ℝ) :=
      (hK.isClosed.isOpen_compl.eventually_mem ha).mono fun x hx => (out t ht x hx).1
    rw [near.fderiv_eq, fderiv_zero, Pi.zero_apply]
  refine continuousOn_of_spatial_derivative (u := fun t => fderiv ℝ (v t)) (a := a)
    (continuousOn_const.congr zero) (fun t ht => ?_) p.hessian
  exact ((p.spatial t ht).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

end Kahler.Schauder
