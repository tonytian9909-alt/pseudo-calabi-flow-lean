module

public import Kahler.PathDistance.MabuchiProjection

/-! # Global zero-energy paths

Flatten a single projected path before extending it to the real line.
The derivative comparison uses only equality on the unit interval.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory TimeIntegral
open scoped ContDiff Manifold

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  {f g : X → ℝ} {r : ℝ}

theorem DarvasPath.LevelZero.globalize {p : b.DarvasPath ν} (hp : p.LevelZero) :
    p.mabuchiLength ∈ (Form.metric b).lengthsL2Within (Form.metric b).energySlice
      (p.φ 0) (p.φ 1) := by
  let := a.realAtlas
  obtain ⟨q,start,finish,len,hq,lo,hi⟩ := p.flat_zero hp
  let τ (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have mem (t : ℝ) : τ t ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one t).property
  have fix {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : τ t = t := by
    simp only [τ,projIcc_of_mem zero_le_one ht]
  let φ := q.φ ∘ τ
  have rep (t : ℝ) : b.Represents (q.u (τ t)) (φ t) := q.rep _ (mem t)
  have h : (Form.metric b).SmoothPath φ := by
    refine ⟨?_,fun t => (b.admissible_iff.mp ⟨_,rep t⟩).2⟩
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    apply (a.joint_contMDiffOn_iff le_rfl univ (Function.uncurry φ)).mpr
    intro i
    refine contDiffOn_projIcc_of_flat zero_le_one (f := fun t y => q.φ t (a.e i y))
      (a.e i).open_source (q.smooth i) ?_ ?_
    · exact lo.mono fun _ e => funext fun y => congrFun e (a.e i y)
    · exact hi.mono fun _ e => funext fun y => congrFun e (a.e i y)
  refine ⟨φ,h,fun t => (Form.mem_energySlice_iff ν).mpr
    ⟨h.slice t,_,rep t,hq _ (mem t)⟩,?_,?_,?_⟩
  · simpa only [φ,Function.comp_apply,fix (left_mem_Icc.mpr zero_le_one)] using start
  · simpa only [φ,Function.comp_apply,fix (right_mem_Icc.mpr zero_le_one)] using finish
  · rw [← len,hq.length_eq]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have vel : TimeIntegral.speed φ t = q.velocity t := by
      funext x
      have d : HasDerivWithinAt (fun s => q.φ s x) (TimeIntegral.speed φ t x) (Icc 0 1) t :=
        ((h.velocity t).2 x).hasDerivWithinAt.congr_of_mem
          (fun s hs => by simp only [φ,Function.comp_apply,fix hs]) ht
      have unique := uniqueDiffOn_Icc zero_lt_one t ht
      exact (d.derivWithin unique).symm.trans ((q.deriv t ht x).derivWithin unique)
    dsimp only [DarvasPath.ambientSpeed]
    rw [(rep t).meanAt_eq ν,vel,fix ht]

theorem lengthsL2Within_of_chain (hb : b.Smooth) (hf : f ∈ (Form.metric b).energySlice)
    (c : Chain (b.mabuchiEdge ν) f g r) :
    r ∈ (Form.metric b).lengthsL2Within (Form.metric b).energySlice f g := by
  obtain ⟨p,rfl,rfl,rfl,hp⟩ := path_of_mabuchiChain hb hf c
  exact hp.globalize

end Kahler.ComplexCover.Potential
