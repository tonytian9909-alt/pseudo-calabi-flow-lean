module

public import Kahler.FiberChart
public import Kahler.FiberThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Low fiber energy on a chart of bounded density

The estimate is in the background probability on the manifold.
Its two changes of units cancel, leaving only the squared density
comparison and the planar constant.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set MeasureTheory Metric
open scoped ContDiff

variable {m : ℕ} {κ X : Type*} [MetricSpace X]
local notation "W" => (Fin (m+1) → ℂ)
local notation "P" => ((Fin m → ℂ) × ℂ)
local notation "λₚ" => ((MeasureTheory.volume.prod MeasureTheory.volume) : Measure P)
local notation "ν₀" => (MeasureTheory.volume : Measure W)
variable (a : ComplexCover (Fin (m+1)) κ X)

def planeProjection (i : κ) (x : X) := ((a.planeParam i).symm x).1

variable {a} [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X] [Nonempty X]

/-- Apply (5.29) and Markov's inequality before returning to the
manifold. Neither the set nor its fibers have to be balls. -/
theorem Potential.fiber_chart_loss (b : a.Potential) (n : ℕ) (hn : 2 ≤ n)
    {c A : ℝ} (hc : 0 < c) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {i : κ} {z : W} {s : ℝ} {D : Set X} {χ : X → ℝ},
      ball z s ⊆ (a.e i).source →
      (∀ y ∈ ball z s, 1 ≤ c * b.density i y ∧ b.density i y ≤ c) →
      IsOpen D → D ⊆ a.e i '' ball z s →
      a.SmoothScalar χ → (∀ x, 0 ≤ χ x) → tsupport χ ⊆ D →
      ∀ τ : ℝ, 0 ≤ τ →
        (b.probability ν₀).real ((D ∩ {x | fiberEnergy (a.planeTest i χ) n
          (a.planeProjection i x) ≤ τ}) ∩ {x | A ≤ χ x}) ≤
        K * τ * (b.probability ν₀).real D := by
  obtain ⟨L,hl,loss⟩ := fiber_sublevel_loss (ν := (MeasureTheory.volume : Measure (Fin m → ℂ))) n hn ha
  refine ⟨c^2 * L,by positivity,?_⟩
  intro i z s D χ src bounds op inc sm nn support τ ht
  let μ := b.probability ν₀
  let Ω := a.planeDomain i D
  let f := a.planeTest i χ
  let e := a.planeParam i
  let E := (Ω ∩ {p | fiberEnergy f n p.1 ≤ τ}) ∩ {p | A ≤ f p}
  have sub : D ⊆ (a.e i).target := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := inc hx
    exact (a.e i).map_source (src hy)
  obtain ⟨reg,comp,inside⟩ := planeTest_regular sm support sub
  have meas : MeasurableSet Ω := (planeDomain_open op).measurableSet
  have mE : MeasurableSet E := (meas.inter (measurableSet_le
    ((contDiff_fiberEnergy reg comp n).continuous.comp continuous_fst).measurable
    measurable_const)).inter (measurableSet_le measurable_const reg.continuous.measurable)
  have est := loss reg comp (planeTest_nonneg nn) meas (planeDomain_compact src inc) inside τ ht
  have up := (b.plane_set_volume hc isOpen_ball src bounds inc mE (inter_subset_left.trans inter_subset_left)).2
  have total := (b.plane_set_volume hc isOpen_ball src bounds inc meas (Subset.refl _)).1
  have mass : μ.real (e '' Ω) ≤ μ.real D :=
    measureReal_mono (by rintro _ ⟨_,h,rfl⟩; exact h.2)
  have cover : ((D ∩ {x | fiberEnergy f n (a.planeProjection i x) ≤ τ}) ∩
      {x | A ≤ χ x}) ⊆ e '' E := by
    intro x hx
    have sx : x ∈ e.target := sub hx.1.1
    refine ⟨e.symm x,⟨⟨planeDomain_coord sub hx.1.1,hx.1.2⟩,?_⟩,e.right_inv sx⟩
    exact hx.2.trans_eq (planeTest_coord (sub hx.1.1)).symm
  have hp := b.referenceMass_pos ν₀
  calc
    _ ≤ μ.real (e '' E) := measureReal_mono cover
    _ ≤ c / b.referenceMass ν₀ * λₚ.real E := up
    _ ≤ c / b.referenceMass ν₀ * (L * τ * (c * b.referenceMass ν₀ * μ.real D)) :=
      mul_le_mul_of_nonneg_left (est.trans (mul_le_mul_of_nonneg_left
        (total.trans (mul_le_mul_of_nonneg_left mass (mul_pos hc hp).le))
        (mul_nonneg hl.le ht))) (div_pos hc hp).le
    _ = _ := by unfold μ; field_simp

end Kahler.ComplexCover
