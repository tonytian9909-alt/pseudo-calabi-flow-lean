module

public import Kahler.Heat.HeatTestPath
public import Kahler.Heat.HeatShiftL2
import Kahler.Energy.CoverAubinFirstVariation
import Kahler.Parabolic.ParabolicExtrema
import Kahler.WeightedAverage
import Mathlib.Tactic.Linarith

/-! # Classical heat paths for the weighted complex Laplacian

For a fixed pair of potentials b and g the generator is the g-Laplacian
multiplied by the density of g relative to b. The conserved measure is
therefore the probability of b. No time derivative at zero is assumed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b g : a.Potential} {v : ℝ → C(X,ℝ)}

/-- The time variable uses the complex generator, without a factor two. -/
structure LCMAHeatPath (b g : a.Potential) (v : ℝ → C(X,ℝ)) : Prop where
  cont : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ici 0 ×ˢ univ)
  space : ∀ t : ℝ, 0 < t → a.Twice (v t)
  deriv : ∀ t : ℝ, ∀ ht : 0 < t, HasDerivAt v (b.lcmaTest g ⟨v t,space t ht⟩) t

namespace LCMAHeatPath

/-- The scalar equation and two joint derivatives on positive-time
charts give the required time derivative in the uniform norm. -/
theorem of_classical
    (cont : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ici 0 ×ˢ univ))
    (reg : ∀ i, ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) => v p.1 (a.e i p.2))
      (Ioi 0 ×ˢ (a.e i).source))
    (eq : ∀ t : ℝ, 0 < t → ∀ x,
      HasDerivAt (fun r => v r x) (Real.exp (b.ratio g x) * g.laplacian (v t) x) t) :
    b.LCMAHeatPath g v := by
  obtain ⟨space,lap⟩ := g.joint_laplacian (v := fun r => v r) isOpen_Ioi reg
  refine ⟨cont,space,fun t ht => ?_⟩
  let F := fun t x => Real.exp (b.ratio g x) * g.laplacian (v t) x
  have cf : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ univ) :=
    ((b.continuous_ratio g).rexp.comp continuous_snd).continuousOn.mul lap
  exact TimeIntegral.deriv_continuousMap (p := v) isOpen_Ioi ht cf eq

/-- At equal metrics the classical Riemannian path runs for half the time. -/
theorem of_heatPath (h : b.HeatPath v) : b.LCMAHeatPath b (fun t => v (t/2)) := by
  refine ⟨h.cont.comp ((continuous_fst.div_const 2).prodMk continuous_snd).continuousOn ?_,
    fun t ht => h.space _ (half_pos ht),h.toHeatEvolution.half_deriv⟩
  exact fun p hp => ⟨div_nonneg hp.1 zero_le_two,mem_univ _⟩

theorem time (h : b.LCMAHeatPath g v) (t : ℝ) (ht : 0 < t) (x : X) :
    HasDerivAt (fun r => v r x) (Real.exp (b.ratio g x) * g.laplacian (v t) x) t :=
  let ev : C(X,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  ev.hasFDerivAt.comp_hasDerivAt t (h.deriv t ht)

/-- At a spatial minimum the weight is positive regardless of the
relative size of the two metrics. -/
theorem nonneg (h : b.LCMAHeatPath g v) (nn : ∀ x, 0 ≤ v 0 x) {s : ℝ} (hs : 0 ≤ s)
    (x : X) : 0 ≤ v s x := by
  rcases hs.eq_or_lt with rfl | pos
  · exact nn x
  by_contra! neg
  obtain ⟨ε,he,small⟩ := exists_between (div_pos (neg_pos.mpr neg) pos)
  let F (p : ℝ × X) := v p.1 p.2 + ε * p.1
  have cf : ContinuousOn F (Icc 0 s ×ˢ univ) :=
    (h.cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).add
      (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨t,y⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(s,x),right_mem_Icc.mpr pos.le,mem_univ x⟩ cf
  change t ∈ Icc (0 : ℝ) s at ht
  have low (r) (hr : r ∈ Icc 0 s) (z : X) : v t y + ε*t ≤ v r z + ε*r :=
    hm (a := (r,z)) ⟨hr,mem_univ z⟩
  have tp : 0 < t := by
    refine ht.1.lt_of_ne ?_
    intro eq
    have endpt := low s (right_mem_Icc.mpr pos.le) x
    rw [← eq] at endpt
    linarith only [endpt,nn y,(lt_div_iff₀ pos).mp small]
  have dt := time_nonpos_of_min (show t ∈ Ioc (0 : ℝ) s from ⟨tp,ht.2⟩)
    (((h.time t tp y).add ((hasDerivAt_id' t).const_mul ε)).hasDerivWithinAt)
    (fun r hr => low r hr y)
  have dx := g.laplacian_nonneg_of_isLocalMin (h.space t tp)
    (x := y) (Eventually.of_forall (fun z => le_of_add_le_add_right (low t ht z)))
  linarith only [dt,he,mul_nonneg (Real.exp_pos (b.ratio g y)).le dx]

variable [Fintype κ] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {φ : X → ℝ}
  (rep : b.Represents g φ) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
local notation "μ" => b.probability ν
local notation "J₂" => ContinuousMap.toLp 2 μ ℝ
include rep w

theorem mass (h : b.LCMAHeatPath g v) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, v s x ∂μ) = ∫ x, v 0 x ∂μ := by
  rcases hs.eq_or_lt with rfl | pos
  · rfl
  let A := WeightedAverage.integral μ
  have c : ContinuousOn (A ∘ v) (Icc 0 s) :=
    A.continuous.comp_continuousOn
      ((ContinuousMap.continuousOn_of_continuousOn_uncurry v h.cont).mono Icc_subset_Ici_self)
  have d (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt (A ∘ v) 0 t := by
    apply (A.hasFDerivAt.comp_hasDerivAt t (h.deriv t ht.1)).congr_deriv
    have zero := g.mean_lap w ν (h.space t ht.1)
    rw [rep.probability_ratio w ν,integral_exp_density (b.continuous_ratio g)] at zero
    rw [show A = WeightedAverage.integral μ from rfl,WeightedAverage.integral_apply]
    exact zero
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) pos c d
  rw [← WeightedAverage.integral_apply,← WeightedAverage.integral_apply]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr pos.ne'))

/-- The nonnegative test, mass identity and generator used in the
shifted inverse and the spectral calculation come from one solution. -/
theorem test (h : b.LCMAHeatPath g v) (nn : ∀ x, 0 ≤ v 0 x) (T : ℝ) :
    HeatTest (b.testL2 ν) (b.lcmaL2 g ν) (J₂ (v 0)) T (fun t => J₂ (v t)) := by
  refine ⟨rfl,(ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp_continuousOn
    ((ContinuousMap.continuousOn_of_continuousOn_uncurry v h.cont).mono Icc_subset_Ici_self),
    ?_,?_,?_⟩
  · intro t ht
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (v t)] with x hx
    exact (h.nonneg nn ht.1 x).trans_eq hx.symm
  · intro t ht
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (v t)),
      integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (v 0))]
    exact h.mass rep w ν ht.1
  · intro t ht
    exact ⟨⟨v t,h.space t ht.1⟩,rfl,
      (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).hasFDerivAt.comp_hasDerivAt t (h.deriv t ht.1)⟩

end LCMAHeatPath
end Kahler.ComplexCover.Potential
