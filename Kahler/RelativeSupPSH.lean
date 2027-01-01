module

public import Kahler.RelativeSupremum
public import Kahler.BoundedPSH
import Kahler.UpperIntegral

/-! # Plurisubharmonicity of a regularized relative supremum

Near the centre of a fixed interior disc all translated discs stay in
the domain. Each bounded competitor satisfies genuine circle comparison
with the upper regularization on these discs. The common upper bound
on their centre values is itself upper semicontinuous, so it persists
under regularization. No measurability of the raw supremum is required.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set Metric Filter Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω : Set E} {H : Set Ω} {h : Ω → ℝ} {x v : E} {r : ℝ}

/-- A compact affine disc in an open set remains there after small translations. -/
theorem eventually_disc_subset (op : IsOpen Ω)
    (inc : ∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ Ω) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) r, y + z • v ∈ Ω := by
  let f (p : E × ℂ) := p.1 + p.2 • v
  have sub : {x} ×ˢ closedBall (0:ℂ) r ⊆ f ⁻¹' Ω := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = x at hy
    subst y
    exact inc z hz
  obtain ⟨U,V,ou,_,hx,hb,fit⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (op.preimage (show Continuous f by unfold f; fun_prop)) sub
  filter_upwards [ou.mem_nhds (hx rfl)] with y hy
  exact fun z hz => fit (show (y,z) ∈ U ×ˢ V from ⟨hy,hb hz⟩)

/-- Disc comparison against a common upper majorant. A lower bound
on the whole family is not needed. -/
theorem boundedPSH.le_circleAverage {u : Ω → ℝ} (hu : boundedPSH Ω u)
    (usc : UpperSemicontinuous h) {C : ℝ} (bd : ∀ y, |h y| ≤ C) (major : u ≤ h)
    (hr : 0 < r) (hx : x ∈ Ω) (inc : ∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ Ω) :
    u ⟨x,hx⟩ ≤ circleAverage (fun z : ℂ => extension Ω h (x + z • v)) 0 r := by
  have edge : ∀ z ∈ sphere (0:ℂ) |r|, x + z • v ∈ Ω := by
    rw [abs_of_pos hr]
    exact fun z hz => inc z (sphere_subset_closedBall hz)
  obtain ⟨p,D,ub⟩ := hu
  have lo := p.2 x v r hr inc
  rw [extension_of_mem hx] at lo
  refine lo.trans (circleAverage_mono (circleIntegrable_extension p.1 ub edge)
    (circleIntegrable_extension usc bd edge) ?_)
  intro z hz
  rw [extension_of_mem (edge z hz),extension_of_mem (edge z hz)]
  exact major _

theorem relativeSup_le_circleAverage (usc : UpperSemicontinuous h)
    {C : ℝ} (bd : ∀ y, |h y| ≤ C) (major : relativeSup (boundedPSH Ω) H ≤ h)
    (hr : 0 < r) (hx : x ∈ Ω) (inc : ∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ Ω) :
    relativeSup (boundedPSH Ω) H ⟨x,hx⟩ ≤
      circleAverage (fun z : ℂ => extension Ω h (x + z • v)) 0 r := by
  refine relativeSup_le (boundedPSH_const Ω (-1)) fun _ hu top obs => ?_
  exact hu.le_circleAverage usc bd ((le_relativeSup hu top obs).trans major) hr hx inc

/-- The least upper semicontinuous majorant of a pointwise supremum of
bounded PSH minorants is PSH if this majorant is bounded. Neither the
raw supremum nor its restriction to a circle needs to be measurable. -/
theorem UpperRegularization.psh_of_minorants {f : Ω → ℝ} (reg : UpperRegularization f h)
    (op : IsOpen Ω) {C : ℝ} (bd : ∀ y, |h y| ≤ C)
    (least : ∀ y a, (∀ u, boundedPSH Ω u → u ≤ f → u y ≤ a) → f y ≤ a) :
    InverseCapacity.psh Ω h := by
  -- Extend h by an upper bound. The extension by 1 alone need not
  -- be upper semicontinuous for unnormalized obstacles.
  let g (y : E) := extension Ω (fun z => h z - C) y + C
  have eq (y : E) (hy : y ∈ Ω) : g y = extension Ω h y := by
    simp only [g,extension_of_mem hy,sub_add_cancel]
  have usc : UpperSemicontinuous g := by
    have shift : UpperSemicontinuous (fun z => h z - C) :=
      (continuous_id.sub continuous_const).comp_upperSemicontinuous reg.usc
        (fun _ _ h => sub_le_sub h le_rfl)
    have sc := upperSemicontinuous_extension op shift
      (fun y => (sub_nonpos.mpr (abs_le.mp (bd y)).2).trans zero_le_one)
    exact (continuous_id.add continuous_const).comp_upperSemicontinuous sc
      (fun _ _ h => add_le_add h le_rfl)
  have ext (y : E) : |g y| ≤ max C |1+C| := by
    by_cases hy : y ∈ Ω
    · rw [eq y hy,extension_of_mem hy]
      exact (bd _).trans (le_max_left _ _)
    · simp only [g,extension_of_notMem hy]
      exact le_max_right _ _
  refine ⟨reg.usc,?_⟩
  intro x v r hr inc
  have hx : x ∈ Ω := by simpa using inc 0 (mem_closedBall_self hr.le)
  have sphere_eq {y : E} (hy : ∀ z ∈ closedBall (0:ℂ) r, y + z • v ∈ Ω) :
      circleAverage (fun z : ℂ => g (y + z • v)) 0 r =
        circleAverage (fun z : ℂ => extension Ω h (y + z • v)) 0 r := by
    apply circleAverage_congr_sphere
    rw [abs_of_pos hr]
    exact fun z hz => eq _ (hy z (sphere_subset_closedBall hz))
  rw [extension_of_mem hx,← sphere_eq inc]
  have sc := (upperSemicontinuous_circleAverage usc ext v r).comp
    (continuous_subtypeVal (p := fun y => y ∈ Ω))
  refine reg.le_of_eventually_le sc ?_
  have near := (continuous_subtypeVal.continuousAt (x := (⟨x,hx⟩ : Ω))).tendsto.eventually
    (eventually_disc_subset op inc)
  filter_upwards [near] with y hy
  refine least y _ fun _ hu le => ?_
  exact (hu.le_circleAverage reg.usc bd (le.trans reg.major) hr y.property hy).trans_eq
    (sphere_eq hy).symm

/-- The regularized extremal function satisfies the disc submean
inequality for arbitrary obstacle sets, including nonmeasurable ones. -/
theorem UpperRegularization.psh (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h)
    (op : IsOpen Ω) : InverseCapacity.psh Ω h := by
  have c := boundedPSH_const Ω (-1)
  have range := reg.mem c
  have bd (y : Ω) : |h y| ≤ 1 := abs_le.mpr ⟨(range y).1,(range y).2.trans zero_le_one⟩
  refine reg.psh_of_minorants op bd fun _ _ bound => ?_
  exact relativeSup_le c fun u hu top obs => bound u hu (le_relativeSup hu top obs)

end Kahler.InverseCapacity
