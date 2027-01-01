module

public import Kahler.PathDistance.MabuchiAmbient
public import Kahler.PathDistance.MabuchiDistance
public import Kahler.PathDistance.D1Metric

/-! # Smooth Mabuchi lengths from the background form

The set S selects the potentials allowed along a path. The ambient
distance allows all positive perturbations. Lengths in top-power
units are compared before taking either infimum.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set TimeIntegral
open scoped Pointwise

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MeasurableSpace X]

namespace Form
variable [TopologicalSpace X] {a : ComplexCover I κ X} (G : a.Form)

/-- L² length with moving probability volume. -/
def lengthL2 (φ : ℝ → X → ℝ) :=
  ∫ t in (0:ℝ)..1, Real.sqrt (G.meanAt (φ t) (fun x => speed φ t x ^ 2))

/-- Chen–Zheng §3, with the full top power as volume element. -/
def lengthTopL2 (φ : ℝ → X → ℝ) :=
  ∫ t in (0:ℝ)..1, Real.sqrt (∫ x, speed φ t x ^ 2 ∂G.perturbedVolume (φ t))

def lengthsL2Within (S : Set (X → ℝ)) (f g : X → ℝ) : Set ℝ :=
  {r | ∃ φ, G.SmoothPath φ ∧ (∀ t, φ t ∈ S) ∧ φ 0 = f ∧ φ 1 = g ∧ G.lengthL2 φ = r}

def distanceL2Within (S : Set (X → ℝ)) (f g : X → ℝ) := sInf (G.lengthsL2Within S f g)

def distanceL2 := G.distanceL2Within univ

def distanceTopL2 (f g : X → ℝ) :=
  sInf {r | ∃ φ, G.SmoothPath φ ∧ φ 0 = f ∧ φ 1 = g ∧ G.lengthTopL2 φ = r}

omit [Fintype κ] in
theorem distanceL2Within_le {S : Set (X → ℝ)} {f g : X → ℝ} {r : ℝ}
    (h : r ∈ G.lengthsL2Within S f g) : G.distanceL2Within S f g ≤ r := by
  refine csInf_le ⟨0,?_⟩ h
  rintro _ ⟨φ,_,_,_,_,rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

end Form

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {f g : X → ℝ}
  (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]

namespace Form.SmoothPath
variable {φ : ℝ → X → ℝ} (h : (metric b).SmoothPath φ)
include h ν

theorem lengthTopL2_eq :
    (metric b).lengthTopL2 φ = Real.sqrt b.topMass * (metric b).lengthL2 φ := by
  obtain ⟨u,rep⟩ := h.represents
  rw [lengthTopL2, lengthL2, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(rep t).meanAt_eq ν, (rep t).perturbedVolume_eq, Potential.integral_topPower,
    (rep t).topMass_eq, Potential.probability_eq_riemannian _ ν, Real.sqrt_mul b.topMass_pos.le]

/-- Restriction to a chart path retains both ambient lengths. -/
theorem chartPath :
    ∃ p : b.DarvasPath ν, p.φ = φ ∧ p.ambientLength = (metric b).lengthL2 φ ∧
      p.length = (metric b).lengthL1 φ := by
  obtain ⟨u,rep⟩ := h.represents
  let p := Potential.DarvasPath.of_smooth b ν φ u (fun t _ => rep t)
    (fun i => (h.charts i).mono (prod_mono (subset_univ _) Subset.rfl))
  have vel (t : ℝ) (ht : t ∈ Icc 0 1) : p.velocity t = speed φ t := by
    funext x
    exact (((h.velocity t).2 x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht))
  refine ⟨p,rfl,?_,?_⟩
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [Potential.DarvasPath.ambientSpeed]
    rw [vel t ht, (rep t).meanAt_eq ν]
    rfl
  · rw [h.lengthL1_eq ν rep]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [vel t ht]
    rfl

end Form.SmoothPath

namespace Potential

include ν in
theorem distanceTopL2_eq (b : a.Potential) (f g : X → ℝ) :
    (Form.metric b).distanceTopL2 f g =
      Real.sqrt b.topMass * (Form.metric b).distanceL2 f g := by
  change _ = Real.sqrt b.topMass • sInf ((Form.metric b).lengthsL2Within univ f g)
  rw [← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg _)]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨φ,h,start,finish,rfl⟩
    exact mem_smul_set.mpr ⟨_,⟨φ,h,fun _ => mem_univ _,start,finish,rfl⟩,
      (h.lengthTopL2_eq ν).symm⟩
  · rintro ⟨_,⟨φ,h,_,start,finish,rfl⟩,rfl⟩
    exact ⟨φ,h,start,finish,h.lengthTopL2_eq ν⟩

end Potential
end Kahler.ComplexCover
