module

public import Kahler.PathDistance.MabuchiSpeed
public import Kahler.FormSlice

/-! # Distance to a nearer competitor in the zero-energy slice

Only an upper bound on path distance is needed. No minimizer, geodesic
regularity, or separation theorem is assumed for the path construction.
-/
@[expose] public section
noncomputable section
namespace Kahler

/-- Only the two relevant pairs must be linked. This matters when vertices
are arbitrary functions and only the admissible ones are endpoints. -/
theorem Chain.distance_le_twice_of_nearer {X : Type*} {w : X → X → ℝ → Prop} {x y z : X}
    (xy : ∃ r, Chain w x y r) (yz : ∃ s, Chain w y z s)
    (near : distance w y z ≤ distance w y x) :
    distance w x z ≤ 2 * distance w x y := by
  rw [symm w y x] at near
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl near)
  refine sub_le_iff_le_add.mp (le_csInf xy fun r p => sub_le_iff_le_add.mpr ?_)
  refine sub_le_iff_le_add'.mp (le_csInf yz fun s q => sub_le_iff_le_add'.mpr ?_)
  exact (append p q).distance_le

namespace ComplexCover.Potential
open MeasureTheory Set
variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} (b : a.Potential) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
  {f g ρ : X → ℝ}

/-- The path length in the top-power volume units of (7.6) has one
factor of √V. The metric along the projected path is unchanged. -/
theorem DarvasPath.length_topPower {b : a.Potential} {ν : Measure (I → ℂ)}
    [ν.IsAddHaarMeasure] (p : b.DarvasPath ν) :
    (∫ t in (0:ℝ)..1, Real.sqrt (∫ x, p.centeredVelocity t x ^ 2
      ∂(Form.metric b).perturbedVolume (p.normalized t))) =
      Real.sqrt b.topMass * p.mabuchiLength := by
  rw [mabuchiLength, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  obtain ⟨rep,_,eq⟩ := p.normalized_rep ht
  dsimp only
  rw [rep.perturbedVolume_eq, integral_topPower, rep.topMass_eq,
    ← probability_eq_riemannian _ ν, eq, Real.sqrt_mul b.topMass_pos.le]
  rfl

def mabuchiEdge (f g : X → ℝ) (r : ℝ) : Prop :=
  ∃ p : b.DarvasPath ν, p.normalized 0 = f ∧ p.normalized 1 = g ∧ p.mabuchiLength = r

/-- Infimum of normalized L² lengths of finite chains of projected smooth
paths. We use the moving probability measure throughout. -/
def mabuchiDistance := Chain.distance (b.mabuchiEdge ν)

theorem mabuchi_affine (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice) :
    ∃ p : b.DarvasPath ν, Chain (b.mabuchiEdge ν) f g p.mabuchiLength ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.velocity t = g - f := by
  obtain ⟨sf,u,uf,eu⟩ := (Form.mem_energySlice_iff ν).mp hf
  obtain ⟨sg,v,vg,ev⟩ := (Form.mem_energySlice_iff ν).mp hg
  obtain ⟨p,start,finish,seg,vel⟩ := b.darvas_affine_with ν uf vg sf sg
  refine ⟨p,.edge p.mabuchiLength_nonneg ⟨p,?_,?_,rfl⟩,vel⟩
  · funext x
    rw [DarvasPath.normalized,DarvasPath.energy,start,seg,segment_zero,eu,sub_zero]
  · funext x
    rw [DarvasPath.normalized,DarvasPath.energy,finish,seg,segment_one,ev,sub_zero]

theorem mabuchiDistance_le (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice)
    {l h : ℝ} (bound : ∀ x, g x - f x ∈ Icc l h) :
    b.mabuchiDistance ν f g ≤ (h-l)/2 := by
  obtain ⟨p,edge,vel⟩ := b.mabuchi_affine ν hf hg
  refine edge.distance_le.trans (p.mabuchiLength_le fun t ht x => ?_)
  rw [vel t ht]
  exact bound x

/-- The distance step of Chen–Zheng (7.6). Any competitor at least as
close to g as f suffices. In particular, f can be the reference cscK
potential and ρ any nearest point in an orbit containing f. -/
theorem mabuchi_projection_le (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice)
    (hρ : ρ ∈ (Form.metric b).energySlice) (near : b.mabuchiDistance ν g ρ ≤ b.mabuchiDistance ν g f)
    {ε : ℝ} (bound : ∀ x, |g x - f x| ≤ ε) :
    b.mabuchiDistance ν f ρ ≤ 2 * b.mabuchiDistance ν f g ∧
    b.mabuchiDistance ν f g ≤ ε := by
  obtain ⟨p,fg,_⟩ := b.mabuchi_affine ν hf hg
  obtain ⟨q,gρ,_⟩ := b.mabuchi_affine ν hg hρ
  refine ⟨Chain.distance_le_twice_of_nearer ⟨_,fg⟩ ⟨_,gρ⟩ near, ?_⟩
  exact (b.mabuchiDistance_le ν hf hg (fun x => abs_le.mp (bound x))).trans (by linarith)

/-- Reference potential zero, on the same slice as the static comparisons. -/
theorem mabuchi_projection_zero (hg : g ∈ (Form.metric b).energySlice)
    (hρ : ρ ∈ (Form.metric b).energySlice)
    (near : b.mabuchiDistance ν g ρ ≤ b.mabuchiDistance ν g 0)
    {ε : ℝ} (bound : ∀ x, |g x| ≤ ε) :
    b.mabuchiDistance ν 0 ρ ≤ 2 * ε := by
  have h0 : (0 : X → ℝ) ∈ (Form.metric b).energySlice := by
    refine (Form.mem_energySlice_iff ν).mpr
      ⟨fun _ => contDiffOn_const,b,b.represents_self,?_⟩
    simp [aubinMabuchi,segmentMean]
  obtain ⟨step,cap⟩ := b.mabuchi_projection_le ν h0 hg hρ near
    (ε := ε) (fun x => by simpa using bound x)
  exact step.trans (mul_le_mul_of_nonneg_left cap zero_le_two)

end ComplexCover.Potential
end Kahler
