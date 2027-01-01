module

public import Kahler.PathDistance.D1Reparam
public import Kahler.JointAtlas
public import Mathlib.Topology.Order.ProjIcc

/-! # Smooth paths on the entire parameter line

Flatten both ends before extending by constants. The projection to
the unit interval does not have a derivative at the endpoints. Only
the composite with the flattened path is differentiated there.
-/
@[expose] public section
namespace Kahler
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

/-- Projection onto a closed interval preserves joint smoothness for
families constant in time near each endpoint. -/
theorem contDiffOn_projIcc_of_flat
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Set E}
    {l r : ℝ} (lr : l ≤ r) {f : ℝ → E → B} (op : IsOpen U)
    (reg : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc l r ×ˢ U))
    (left : ∀ᶠ s in 𝓝 l, f s = f l) (right : ∀ᶠ s in 𝓝 r, f s = f r) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => f (projIcc l r lr z.1) z.2) (univ ×ˢ U) := by
  let τ (s : ℝ) : ℝ := projIcc l r lr s
  have ct : Continuous τ := continuous_subtypeVal.comp continuous_projIcc
  rintro ⟨t,y⟩ ⟨_,hy⟩
  by_cases interior : t ∈ Ioo l r
  · have h := reg.contDiffAt (prod_mem_nhds (Icc_mem_nhds interior.1 interior.2) (op.mem_nhds hy))
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds interior)] with z hz
    rw [projIcc_of_mem lr (Ioo_subset_Icc_self hz)]
    rfl
  have flat : ∀ᶠ s in 𝓝 (τ t), f s = f (τ t) := by
    rcases le_or_gt t l with tl | lt
    · rwa [show τ t = l by simp only [τ,projIcc_of_le_left lr tl]]
    · have rt : r ≤ t := le_of_not_gt fun tr => interior ⟨lt,tr⟩
      rwa [show τ t = r by simp only [τ,projIcc_of_right_le lr rt]]
  have slice : ContDiffOn ℝ ∞ (f (τ t)) U :=
    reg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz =>
      ⟨(projIcc l r lr t).property,hz⟩
  have d := (slice.contDiffAt (op.mem_nhds hy)).comp (t,y) contDiffAt_snd
  refine (d.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [continuousAt_fst.eventually (ct.continuousAt.eventually flat)] with z hz
  exact congrFun hz z.2

namespace ComplexCover.Potential.DarvasPath
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Every admissible piece admits a globally smooth competitor with
the same endpoints and length, with a genuine velocity at every time. -/
theorem globalize (p : b.DarvasPath ν) :
    letI := a.realAtlas
    ∃ (φ : ℝ → X → ℝ) (u : ℝ → a.Potential) (v : ℝ → X → ℝ),
      φ 0 = p.φ 0 ∧ φ 1 = p.φ 1 ∧ (∀ t, b.Represents (u t) (φ t)) ∧
      ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry φ) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (v t x) t) ∧
      (∫ t in (0:ℝ)..1, ∫ x, |v t x| ∂(u t).probability ν) = p.length := by
  let := a.realAtlas
  obtain ⟨q,start,finish,len,lo,hi⟩ := p.flat
  let τ (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  let φ := q.φ ∘ τ
  let u := q.u ∘ τ
  let v (t : ℝ) (x : X) := _root_.deriv (fun s => φ s x) t
  have fixed {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : τ t = t := by
    simp only [τ,projIcc_of_mem zero_le_one ht]
  have charts (i : κ) :
      ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
        (univ ×ˢ (a.e i).source) := by
    refine contDiffOn_projIcc_of_flat zero_le_one (f := fun t y => q.φ t (a.e i y))
      (a.e i).open_source (q.smooth i) ?_ ?_
    · exact lo.mono fun _ h => funext fun y => congrFun h (a.e i y)
    · exact hi.mono fun _ h => funext fun y => congrFun h (a.e i y)
  have diff := a.time_regular (φ := φ) (I := univ) fun i => by
    rw [interior_univ]
    exact (charts i).of_le (by simp)
  have dv (t : ℝ) (x : X) : HasDerivAt (fun s => φ s x) (v t x) t :=
    (diff.2.2 t (by simp) x).hasDerivAt
  refine ⟨φ,u,v,?_,?_,fun t => q.rep _ (projIcc 0 1 zero_le_one t).property,?_,dv,?_⟩
  · simpa only [φ,Function.comp_apply,fixed (left_mem_Icc.mpr zero_le_one)] using start
  · simpa only [φ,Function.comp_apply,fixed (right_mem_Icc.mpr zero_le_one)] using finish
  · have m := (a.joint_contMDiffOn_iff le_rfl univ (Function.uncurry φ)).mpr charts
    rwa [univ_prod_univ,contMDiffOn_univ] at m
  · rw [← len,length]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have velocity (x : X) : v t x = q.velocity t x := by
      have d : HasDerivWithinAt (fun s => q.φ s x) (v t x) (Icc 0 1) t :=
        (dv t x).hasDerivWithinAt.congr_of_mem
          (fun s hs => by simp only [φ,Function.comp_apply,fixed hs]) ht
      have unique := uniqueDiffOn_Icc zero_lt_one t ht
      exact (d.derivWithin unique).symm.trans ((q.deriv t ht x).derivWithin unique)
    simp only [velocity, u, Function.comp_apply, fixed ht]

end ComplexCover.Potential.DarvasPath
end Kahler
