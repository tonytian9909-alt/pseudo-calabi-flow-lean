module

public import Kahler.PathDistance.D1Comparison
public import Kahler.RechartJoint
public import Kahler.RechartNormalization

/-! # Ambient Darvas distances under refinement of the atlas

Every smooth path lifts and descends with the same scalar function,
velocity and moving probability measure. No normalization or restriction
to paths in the zero-energy slice is used. The endpoint comparison thus
has the very same constant after a change of charts.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]

section
variable [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Transfer a path whenever the representatives have the same measure
and the fixed scalar path is jointly smooth in the new charts. -/
theorem Potential.DarvasPath.transfer (p : b.DarvasPath ν) {c : ComplexCover ι J M}
    (d : c.Potential)
    (lift : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v, d.Represents v (p.φ t) ∧
      v.probability ν = (p.u t).probability ν)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => p.φ z.1 (c.e i z.2))
      (Icc (0 : ℝ) 1 ×ˢ (c.e i).source)) :
    ∃ q : d.DarvasPath ν, q.φ = p.φ ∧ q.velocity = p.velocity ∧ q.length = p.length := by
  have all (t : ℝ) : ∃ v, t ∈ Icc (0 : ℝ) 1 → d.Represents v (p.φ t) ∧
      v.probability ν = (p.u t).probability ν := by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨v,hv⟩ := lift t h
      exact ⟨v,fun _ => hv⟩
    · exact ⟨d,fun ht => (h ht).elim⟩
  choose v hv using all
  have speed : EqOn (fun t => ∫ x, |p.velocity t x| ∂(v t).probability ν)
      (fun t => ∫ x, |p.velocity t x| ∂(p.u t).probability ν) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [(hv t ht).2]
  exact ⟨⟨p.φ,v,p.velocity,fun t ht => (hv t ht).1,reg,p.deriv,p.continuous,
    p.integrable.congr (speed.symm.mono uIoc_subset_uIcc)⟩,rfl,rfl,
    intervalIntegral.integral_congr speed⟩

namespace Rechart
variable (r : a.Rechart J) (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem probability_of_represents {u : a.Potential} {v : r.atlas.Potential} {f : M → ℝ}
    (p : b.Represents u f) (q : (r.pull b).Represents v f) :
    v.probability ν = u.probability ν :=
  ((q.zero_of_same (r.represents p)).probability_eq_of_zero ν).trans (r.probability u ν)

theorem darvasPath (p : b.DarvasPath ν) :
    ∃ q : (r.pull b).DarvasPath ν, q.φ = p.φ ∧ q.velocity = p.velocity ∧ q.length = p.length :=
  p.transfer _ (fun t ht => ⟨_,r.represents (p.rep t ht),r.probability _ ν⟩)
    ((r.joint_iff le_rfl _ p.φ).mpr p.smooth)

theorem darvasPath_of_pull (q : (r.pull b).DarvasPath ν) :
    ∃ p : b.DarvasPath ν, p.φ = q.φ ∧ p.velocity = q.velocity ∧ p.length = q.length := by
  refine q.transfer _ ?_ ((r.joint_iff le_rfl _ q.φ).mp q.smooth)
  intro t ht
  obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨_,q.rep t ht⟩
  exact ⟨u,p,(r.probability_of_represents b ν p (q.rep t ht)).symm⟩

theorem darvasEdge_iff (f g : M → ℝ) (l : ℝ) :
    (r.pull b).darvasEdge ν f g l ↔ b.darvasEdge ν f g l := by
  constructor
  · rintro ⟨q,rfl,rfl,rfl⟩
    obtain ⟨p,val,_,len⟩ := r.darvasPath_of_pull b ν q
    exact ⟨p,congrFun val 0,congrFun val 1,len⟩
  · rintro ⟨p,rfl,rfl,rfl⟩
    obtain ⟨q,val,_,len⟩ := r.darvasPath b ν p
    exact ⟨q,congrFun val 0,congrFun val 1,len⟩

theorem darvasDistance (f g : M → ℝ) :
    (r.pull b).darvasDistance ν f g = b.darvasDistance ν f g := by
  have edges : (r.pull b).darvasEdge ν = b.darvasEdge ν := by
    funext u v l
    exact propext (r.darvasEdge_iff b ν u v l)
  rw [Potential.darvasDistance, Potential.darvasDistance, edges]

end Rechart
end

namespace Rechart
variable [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) (b : a.Potential)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem smoothDistance (f g : M → ℝ) :
    (r.pull b).smoothDistance ν f g = b.smoothDistance ν f g := by
  simp only [Potential.smoothDistance, r.darvasEdge_iff]

theorem darvasLower_iff :
    External.DarvasLower (r.pull b) ν ↔ External.DarvasLower b ν := by
  constructor
  · rintro ⟨C,gt,lower⟩
    refine ⟨C,gt,fun u v f g p q hf hg => ?_⟩
    simpa only [r.probability, r.smoothDistance] using
      lower _ _ f g (r.represents p) (r.represents q) (r.smooth hf) (r.smooth hg)
  · rintro ⟨C,gt,lower⟩
    refine ⟨C,gt,fun u v f g p q hf hg => ?_⟩
    obtain ⟨u',p'⟩ := (r.admissible_iff b).mp ⟨u,p⟩
    obtain ⟨v',q'⟩ := (r.admissible_iff b).mp ⟨v,q⟩
    rw [r.probability_of_represents b ν p' p, r.probability_of_represents b ν q' q,
      r.smoothDistance]
    exact lower u' v' f g p' q' (r.smooth_iff.mp hf) (r.smooth_iff.mp hg)

end Rechart
end Kahler.ComplexCover
