module

public import Kahler.PathDistance.MabuchiExtension

/-! # Ambient and zero-energy Mabuchi distances

On the zero-energy slice the smooth length set agrees with the set of
projected chain lengths. Allowing paths to leave the slice preserves the
infimum because projection fixes both endpoints and contracts L² length.
The L¹ comparison uses the ambient L² length before projection.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {f g : X → ℝ}

namespace DarvasPath
variable {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  (p : b.DarvasPath ν) {t : ℝ}

theorem energy_eq_zero_of_mem (ht : t ∈ Icc 0 1)
    (h : p.φ t ∈ (Form.metric b).energySlice) : p.energy t = 0 :=
  ((p.rep t ht).aubinEnergy_eq ν).symm.trans h.2

theorem normalized_of_mem (ht : t ∈ Icc 0 1)
    (h : p.φ t ∈ (Form.metric b).energySlice) : p.normalized t = p.φ t := by
  funext x
  rw [normalized,p.energy_eq_zero_of_mem ht h,sub_zero]

end DarvasPath

variable (b : a.Potential) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]

/-- The start lies in the slice so even the empty chain can be realized. -/
theorem lengthsL2Within_eq (hb : b.Smooth) (hf : f ∈ (Form.metric b).energySlice) :
    (Form.metric b).lengthsL2Within (Form.metric b).energySlice f g =
      {s | Chain (b.mabuchiEdge ν) f g s} := by
  ext r
  refine ⟨?_,lengthsL2Within_of_chain hb hf⟩
  rintro ⟨φ,h,all,rfl,rfl,rfl⟩
  obtain ⟨p,rfl,len,_⟩ := h.chartPath ν
  have z : p.LevelZero := fun t ht => p.energy_eq_zero_of_mem ht (all t)
  rw [← len,← z.length_eq]
  exact Chain.edge p.mabuchiLength_nonneg
    ⟨p,z.normalized_eq (left_mem_Icc.mpr zero_le_one),
      z.normalized_eq (right_mem_Icc.mpr zero_le_one),rfl⟩

theorem distanceL2Within_eq_mabuchiDistance (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice) :
    (Form.metric b).distanceL2Within (Form.metric b).energySlice f g =
      b.mabuchiDistance ν f g := by
  rw [Form.distanceL2Within,b.lengthsL2Within_eq ν hb hf]
  rfl

/-- Only the endpoints of the ambient paths must have zero energy. -/
theorem distanceL2_eq_mabuchiDistance (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice) :
    (Form.metric b).distanceL2 f g = b.mabuchiDistance ν f g := by
  obtain ⟨p,c,_⟩ := b.mabuchi_affine ν hf hg
  have ambient {r : ℝ} (e : Chain (b.mabuchiEdge ν) f g r) :
      r ∈ (Form.metric b).lengthsL2Within univ f g := by
    obtain ⟨φ,h,_,start,finish,len⟩ := lengthsL2Within_of_chain hb hf e
    exact ⟨φ,h,fun _ => mem_univ _,start,finish,len⟩
  apply le_antisymm
  · exact le_csInf ⟨p.mabuchiLength,c⟩ fun _ e => (Form.metric b).distanceL2Within_le (ambient e)
  · refine le_csInf ⟨p.mabuchiLength,ambient c⟩ ?_
    rintro _ ⟨φ,h,_,rfl,rfl,rfl⟩
    obtain ⟨q,rfl,len,_⟩ := h.chartPath ν
    have e : Chain (b.mabuchiEdge ν) (q.φ 0) (q.φ 1) q.mabuchiLength :=
      .edge q.mabuchiLength_nonneg ⟨q,q.normalized_of_mem (left_mem_Icc.mpr zero_le_one) hf,
        q.normalized_of_mem (right_mem_Icc.mpr zero_le_one) hg,rfl⟩
    exact e.distance_le.trans (q.mabuchiLength_le_ambientLength.trans_eq len)

/-- Recover the unnormalized volume convention in Chen–Zheng. -/
theorem distanceTopL2_eq_mabuchiDistance (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice) :
    (Form.metric b).distanceTopL2 f g = Real.sqrt b.topMass * b.mabuchiDistance ν f g := by
  rw [b.distanceTopL2_eq ν,b.distanceL2_eq_mabuchiDistance ν hb hf hg]

/-- Ambient comparison for arbitrary smooth admissible endpoints. -/
theorem distanceL1_le_distanceL2 (hf : (Form.metric b).smoothPotential 1 f)
    (hg : (Form.metric b).smoothPotential 1 g) :
    (Form.metric b).distanceL1 f g ≤ (Form.metric b).distanceL2 f g := by
  let μ := (MeasureTheory.volume : Measure (I → ℂ))
  obtain ⟨p,start,finish,_⟩ := b.darvas_affine μ
    (Form.smoothPotential_one_iff.mp hf) (Form.smoothPotential_one_iff.mp hg)
  have path : p.length ∈ (Form.metric b).lengthsL1 f g := by
    rw [b.lengthsL1_eq μ]
    exact ⟨p,start,finish,rfl⟩
  obtain ⟨φ,h,s,t,_⟩ := path
  rw [b.distanceL1_eq_smoothDistance μ,Form.distanceL2,Form.distanceL2Within]
  refine le_csInf ⟨_,φ,h,fun _ => mem_univ _,s,t,rfl⟩ ?_
  rintro _ ⟨ψ,k,_,rfl,rfl,rfl⟩
  obtain ⟨q,rfl,len,_⟩ := k.chartPath μ
  exact (b.smoothDistance_le μ (r := q.length) ⟨q,rfl,rfl,rfl⟩).trans
    (q.length_le_ambientLength.trans_eq len)

theorem distanceL1_le_mabuchiDistance (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice) :
    (Form.metric b).distanceL1 f g ≤ b.mabuchiDistance ν f g :=
  (b.distanceL1_le_distanceL2 hf.1 hg.1).trans_eq (b.distanceL2_eq_mabuchiDistance ν hb hf hg)

end Kahler.ComplexCover.Potential
