module

public import Kahler.PathDistance.LocalMabuchiMetric
public import Kahler.ChartMetric

/-! # Ambient Mabuchi distance on the closed unit interval

At zero-energy endpoints the infimum is unchanged whether one uses
whole-line smooth paths, smooth paths on the closed unit interval, or
finite chains of the latter. The intermediate vertices of a chain need
not have zero energy. Projection normalizes each shared vertex once.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

/-- A vertex map that shortens edges to chains shortens arbitrary
chains. No global connectedness of the edge relation is necessary. -/
theorem Chain.map_le {X Y : Type*} {w : X → X → ℝ → Prop} {v : Y → Y → ℝ → Prop}
    {x y : X} {r : ℝ} (p : Chain w x y r) (F : X → Y)
    (edge : ∀ x y r, w x y r → ∃ s ≤ r, Chain v (F x) (F y) s) :
    ∃ s ≤ r, Chain v (F x) (F y) s := by
  induction p with
  | refl => exact ⟨_,le_rfl,.refl _⟩
  | edge _ e => exact edge _ _ _ e
  | reverse _ ih =>
    obtain ⟨s,hs,q⟩ := ih
    exact ⟨s,hs,q.reverse⟩
  | append _ _ ih jh =>
    obtain ⟨s,hs,p⟩ := ih
    obtain ⟨t,ht,q⟩ := jh
    exact ⟨s+t,add_le_add hs ht,p.append q⟩

namespace ComplexCover.Form.LocallyKahler

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "μ" => (volume : Measure (ι → ℂ))
local notation "B" => Form.metric h.potential

/-- One smooth interval path, with its unprojected probability L² length. -/
def intervalEdgeL2 (f g : M → ℝ) (r : ℝ) : Prop :=
  letI := h.potential.chartMetric
  ∃ p : h.potential.DarvasPath μ, p.φ 0 = f ∧ p.φ 1 = g ∧ p.ambientLength = r

def intervalDistanceL2 (f g : M → ℝ) := sInf {r | h.intervalEdgeL2 f g r}

omit [Fintype κ] in
theorem intervalEdgeL2_nonneg {r : ℝ} (e : h.intervalEdgeL2 f g r) : 0 ≤ r := by
  let := h.potential.chartMetric
  obtain ⟨p,_,_,rfl⟩ := e
  exact p.mabuchiLength_nonneg.trans p.mabuchiLength_le_ambientLength

/-- An arbitrary piecewise smooth path projects to a chain between
the same normalized endpoints without increasing total length. -/
theorem distanceL2_le_intervalChain (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    {r : ℝ} (c : Chain h.intervalEdgeL2 f g r) : G.distanceL2 f g ≤ r := by
  let := h.potential.chartMetric
  let N (z : M → ℝ) := fun x => z x - (B).aubinEnergy z
  have fix {z} (hz : z ∈ G.energySlice) : N z = z := by
    rw [← h.energySlice_eq] at hz
    exact funext fun x => by simp only [N,hz.2,sub_zero]
  have short : ∃ s ≤ r, Chain (h.potential.mabuchiEdge μ) (N f) (N g) s := by
    refine c.map_le N ?_
    rintro _ _ _ ⟨p,rfl,rfl,rfl⟩
    have eq (t : ℝ) (ht : t ∈ Icc 0 1) : p.normalized t = N (p.φ t) := by
      funext x
      unfold N
      rw [(p.rep t ht).aubinEnergy_eq μ]
      rfl
    exact ⟨_,p.mabuchiLength_le_ambientLength,.edge p.mabuchiLength_nonneg
      ⟨p,eq 0 (left_mem_Icc.mpr zero_le_one),eq 1 (right_mem_Icc.mpr zero_le_one),rfl⟩⟩
  rw [fix hf,fix hg] at short
  obtain ⟨_,le,chain⟩ := short
  rw [h.distanceL2_eq_mabuchiDistance μ hf hg]
  exact chain.distance_le.trans le

/-- The interval path may leave the normalized slice. -/
theorem distanceL2_eq_intervalDistanceL2 (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceL2 f g = h.intervalDistanceL2 f g := by
  let := h.potential.chartMetric
  have start : f ∈ (B).energySlice := h.energySlice_eq.symm ▸ hf
  obtain ⟨_,chain,_⟩ := h.potential.mabuchi_affine μ start (h.energySlice_eq.symm ▸ hg)
  have path {r} (c : Chain (h.potential.mabuchiEdge μ) f g r) : h.intervalEdgeL2 f g r := by
    obtain ⟨p,left,right,len,level⟩ := Potential.path_of_mabuchiChain h.smooth start c
    exact ⟨p,left,right,level.length_eq.symm.trans len⟩
  refine le_antisymm (le_csInf ⟨_,path chain⟩ fun r e =>
    h.distanceL2_le_intervalChain hf hg (.edge (h.intervalEdgeL2_nonneg e) e)) ?_
  rw [h.distanceL2_eq_mabuchiDistance μ hf hg]
  exact le_csInf ⟨_,chain⟩ fun _ c =>
    csInf_le ⟨0,fun _ e => h.intervalEdgeL2_nonneg e⟩ (path c)

theorem distanceL2_eq_intervalChainDistance (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceL2 f g = Chain.distance h.intervalEdgeL2 f g := by
  let := h.potential.chartMetric
  obtain ⟨p,left,right,_⟩ := h.potential.darvas_affine μ
    (smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hf.1))
    (smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hg.1))
  have e : h.intervalEdgeL2 f g p.ambientLength := ⟨p,left,right,rfl⟩
  have edge {r} (a : h.intervalEdgeL2 f g r) : Chain h.intervalEdgeL2 f g r :=
    .edge (h.intervalEdgeL2_nonneg a) a
  refine le_antisymm (le_csInf ⟨_,edge e⟩ fun _ c => h.distanceL2_le_intervalChain hf hg c) ?_
  rw [h.distanceL2_eq_intervalDistanceL2 hf hg]
  exact le_csInf ⟨_,e⟩ fun _ a => (edge a).distance_le

end ComplexCover.Form.LocallyKahler
end Kahler
