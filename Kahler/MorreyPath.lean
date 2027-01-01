module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure

/-! # Differentiating averages along a family of affine rays

Only the image at the time of differentiation needs to lie in the open
domain. Compactness of the direction set gives a common time neighborhood,
including when the prescribed interval starts at zero.
-/
@[expose] public section
namespace Kahler.Morrey
open Set Metric MeasureTheory

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  (ν : Measure W) {U : Set W} {f : W → B} {x v : W}

theorem integral_path_deriv_at [IsFiniteMeasureOnCompacts ν] {K : Set W} {t : ℝ}
    (hk : IsCompact K) (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (inside : MapsTo (fun z => x + t • (v + z)) K U) :
    HasDerivAt (fun s : ℝ => ∫ z in K, f (x + s • (v + z)) ∂ν)
      (∫ z in K, fderiv ℝ f (x + t • (v + z)) (v + z) ∂ν) t := by
  let p (r : ℝ × W) := x + r.1 • (v + r.2)
  have cp : ContDiff ℝ 1 p :=
    contDiff_const.add (contDiff_fst.smul (contDiff_const.add contDiff_snd))
  have sub : ({t} : Set ℝ) ×ˢ K ⊆ p ⁻¹' U := by
    rintro ⟨s,z⟩ ⟨(rfl : s = t),hz⟩
    exact inside hz
  obtain ⟨I,V,hi,_,ht,hv,h⟩ := generalized_tube_lemma isCompact_singleton hk
    (ho.preimage cp.continuous) sub
  have ti := ht (mem_singleton t)
  let F (s : ℝ) (z : W) := f (x + s • (v + z))
  have reg : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ K) :=
    hf.comp cp.contDiffOn (fun _ hz => h ⟨hz.1,hv hz.2⟩)
  have d := hasFDerivAt_integral_of_contDiffOn (μ := ν) (hi.mem_nhds ti)
    hk hk.measure_lt_top.ne Subset.rfl reg
  have int : IntegrableOn (fun z => fderiv ℝ (fun s => F s z) t) K ν :=
    ((reg.fderiv_left hi (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨ti,hz⟩)).integrableOn_compact hk
  refine d.hasDerivAt.congr_deriv ?_
  refine ((ContinuousLinearMap.apply ℝ B (1 : ℝ)).integral_comp_comm int).symm.trans ?_
  apply setIntegral_congr_fun hk.measurableSet
  intro z hz
  have line : HasDerivAt (fun s : ℝ => x + s • (v + z)) (v + z) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v + z)).const_add x
  have df := (hf.contDiffAt (ho.mem_nhds (inside hz))).differentiableAt one_ne_zero
  exact (df.hasFDerivAt.comp_hasDerivAt t line).deriv

theorem integral_path_deriv [FiniteDimensional ℝ W] [ν.IsAddHaarMeasure] {r : ℝ}
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (inside : ∀ t ∈ Icc 0 r, MapsTo (fun z => x + t • (v + z)) (closedBall (0 : W) 1) U) :
    ∀ t ∈ Icc 0 r, HasDerivAt
      (fun s : ℝ => ∫ z in closedBall (0 : W) 1, f (x + s • (v + z)) ∂ν)
      (∫ z in closedBall (0 : W) 1, fderiv ℝ f (x + t • (v + z)) (v + z) ∂ν) t := by
  let := FiniteDimensional.proper ℝ W
  exact fun t ht => integral_path_deriv_at ν (isCompact_closedBall _ _) ho hf (inside t ht)

end Kahler.Morrey
