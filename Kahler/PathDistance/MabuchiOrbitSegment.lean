module

public import Kahler.PathDistance.MabuchiReferences
public import Kahler.UniquePullbackPotential
public import Kahler.PathDistance.MabuchiHorizontal
public import Kahler.PathDistance.MabuchiSegmentDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Intrinsic d₂ segments in a smooth cscK orbit

First lift the endpoint metrics to their unique normalized potentials.
The length comparison then takes place in the ambient space. Only
after extracting a metric segment do we use the comparison inequality.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  (hn : 0 < Fintype.card ι) (crit : G.ConstantScalar)
  (orbit : G.MabuchiOrbitGeodesics) (chen : G.ChenGeodesicMinimum)
  (cmp : G.DarvasLuComparison) {x y : M → ℝ}

include h hn

include crit orbit in
/-- Neither of the two metric pullbacks specifies an additive constant.
Horizontality fixes them simultaneously. -/
theorem smooth_orbit_segment (hx : x ∈ G.orbitSlice 0) (hy : y ∈ G.orbitSlice 0) :
    ∃ φ : ℝ → M → ℝ, G.SmoothPath φ ∧ G.MabuchiEquation φ ∧
      φ 0 = x ∧ φ 1 = y ∧ ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ G.orbitSlice 0 := by
  obtain ⟨σ,memσ,px⟩ := hx.2
  obtain ⟨τ,memτ,py⟩ := hy.2
  let := a.realAtlas
  obtain ⟨φ,p,eq,start,horizontal,p₀,p₁,action⟩ :=
    orbit inferInstance inferInstance inferInstance inferInstance a.complexAtlas_smooth hn
      h.isKahler crit σ memσ τ memτ
  have slice := h.energySlice_of_horizontal p start horizontal
  exact ⟨φ,p,eq,h.eq_of_pull (slice 0 (left_mem_Icc.mpr zero_le_one)) hx.1 p₀ px,
    h.eq_of_pull (slice 1 (right_mem_Icc.mpr zero_le_one)) hy.1 p₁ py,
    fun t ht => ⟨slice t ht,action t ht⟩⟩

include chen in
/-- A minimizing smooth arc realizes the ambient infimum. Cancel the same
positive Riemannian volume factor on both sides. -/
theorem lengthL2_eq_of_mabuchiEquation {φ : ℝ → M → ℝ} (p : G.SmoothPath φ)
    (eq : G.MabuchiEquation φ) : G.lengthL2 φ = G.distanceL2 (φ 0) (φ 1) := by
  let := a.realAtlas
  have best := chen inferInstance inferInstance inferInstance inferInstance
    a.complexAtlas_smooth hn h.isKahler φ p (p.mabuchiEquation_iff_chenEquation.mp eq)
  obtain ⟨c,pos,len,dist⟩ := h.riemannian_comparison
  apply mul_left_cancel₀ pos.ne'
  rw [← len φ p,← dist]
  exact (IsLeast.csInf_eq (s := {r | ∃ ψ, G.SmoothPath ψ ∧ ψ 0 = φ 0 ∧ ψ 1 = φ 1 ∧
      G.riemannianLengthL2 ψ = r}) (a := G.riemannianLengthL2 φ)
    ⟨⟨φ,p,rfl,rfl,rfl⟩,by rintro _ ⟨ψ,q,u,v,rfl⟩; exact best ψ q u v⟩).symm

include crit orbit chen

/-- Metric convexity of the normalized orbit without any NPC assumption. -/
theorem orbit_segment (hx : x ∈ G.orbitSlice 0) (hy : y ∈ G.orbitSlice 0) :
    ∃ ψ : ℝ → M → ℝ, ψ 0 = x ∧ ψ 1 = y ∧
      (∀ t ∈ Icc (0:ℝ) 1, ψ t ∈ G.orbitSlice 0) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        G.distanceL2 (ψ s) (ψ t) = |s - t| * G.distanceL2 x y := by
  obtain ⟨φ,p,eq,hx',hy',mem⟩ := h.smooth_orbit_segment hn crit orbit hx hy
  obtain ⟨ψ,first,last,ran,seg⟩ := h.segment_isometry_of_minimal p
    (fun t ht => (mem t ht).1) (h.lengthL2_eq_of_mabuchiEquation hn chen p eq).le
  rw [hx',hy'] at seg
  refine ⟨ψ,first.trans hx',last.trans hy',fun t ht => ?_,seg⟩
  obtain ⟨s,hs,e⟩ := ran t ht
  exact e.symm ▸ mem s hs

include cmp in
/-- A single normalized midpoint works for all target potentials. -/
theorem orbit_midpoint (hx : x ∈ G.orbitSlice 0) (hy : y ∈ G.orbitSlice 0) :
    ∃ m ∈ G.orbitSlice 0, G.distanceL2 x m = G.distanceL2 x y / 2 ∧
      G.distanceL2 m y = G.distanceL2 x y / 2 ∧ ∀ g ∈ G.energySlice,
        G.distanceL2 g m ^ 2 ≤ (G.distanceL2 g x ^ 2 + G.distanceL2 g y ^ 2) / 2 -
          G.distanceL2 x y ^ 2 / 4 := by
  obtain ⟨ψ,rfl,rfl,mem,seg⟩ := h.orbit_segment hn crit orbit chen hx hy
  have half : (1/2:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨(half_pos zero_lt_one).le,(half_lt_self zero_lt_one).le⟩
  refine ⟨_,mem _ half,?_,?_,fun g hg => ?_⟩
  · rw [seg 0 (left_mem_Icc.mpr zero_le_one) _ half,zero_sub,abs_neg,abs_of_nonneg half.1,
      one_div,inv_mul_eq_div]
  · rw [seg _ half 1 (right_mem_Icc.mpr zero_le_one),abs_of_nonpos (sub_nonpos.mpr half.2)]
    ring
  · let := a.realAtlas
    have dist {u v} (hu : u ∈ G.energySlice) (hv : v ∈ G.energySlice) :=
      h.distanceL2_eq_intervalDistanceL2 hu hv
    have first := (mem 0 (left_mem_Icc.mpr zero_le_one)).1
    have last := (mem 1 (right_mem_Icc.mpr zero_le_one)).1
    have est := cmp a.complexAtlas_smooth hn h.isKahler h ψ (fun t ht => (mem t ht).1.1)
      (fun s hs t ht => by
        rw [← dist (mem s hs).1 (mem t ht).1,← dist first last,seg s hs t ht]) g hg.1 _ half
    rw [← dist hg (mem _ half).1,← dist hg first,← dist hg last,← dist first last] at est
    linarith only [est]

end Kahler.ComplexCover.Form.LocallyKahler
