module

public import Kahler.Pluripotential.PSHLocalLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.Pluripotential.PSHAddition
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Probability averages of continuous plurisubharmonic functions

Take the Bochner integral in the space of continuous functions on K.
The average belongs to the uniform closure of the convex set of
restrictions. This argument needs convexity only on K and makes no
assumptions on the family outside K.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set

/-- A jointly continuous family on a compact parameter space preserves
plurisubharmonicity under probability averaging. -/
theorem ContinuousPSHOn.average {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : Set E} (ck : IsCompact K)
    {f : Y → E → ℝ} (cf : ContinuousOn (Function.uncurry f) (univ ×ˢ K))
    (psh : ∀ y, ContinuousPSHOn K (f y)) :
    ContinuousPSHOn K (fun x => ∫ y, f y x ∂μ) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp ck
  let F : C(Y × ↥K, ℝ) := ⟨fun p => f p.1 p.2, cf.comp_continuous
    (f := fun p : Y × ↥K => (p.1, (p.2 : E))) (by fun_prop) (fun p => ⟨mem_univ _, p.2.property⟩)⟩
  let S : Set C(↥K, ℝ) := {g | ∃ u, ContinuousPSHOn K u ∧ ∀ x : ↥K, g x = u x}
  have convex : Convex ℝ S := by
    rintro g ⟨u,hu,eu⟩ h ⟨v,hv,ev⟩ a b ha hb one
    refine ⟨_, hu.convex_combination hv ha hb one, fun x => ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, eu, ev]
  have int : Integrable F.curry μ :=
    F.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let m := ∫ y, F.curry y ∂μ
  have eval (x : ↥K) : m x = ∫ y, f y x ∂μ := ContinuousMap.integral_apply int x
  have mem : m ∈ closure S := convex.closure.integral_mem isClosed_closure
    (ae_of_all _ fun y => subset_closure ⟨f y, psh y, fun _ => rfl⟩) int
  refine ContinuousPSHOn.of_approx (continuousOn_iff_continuous_domRestrict.mpr
    (m.continuous.congr eval)) fun L _ sub ε he => ?_
  obtain ⟨g,⟨u,hu,eq⟩,close⟩ := Metric.mem_closure_iff.mp mem ε he
  refine ⟨u, hu.mono sub, fun x hx => ?_⟩
  have bound := ContinuousMap.dist_apply_le_dist (f := g) (g := m) ⟨x, sub hx⟩
  rw [eq, eval, Real.dist_eq, dist_comm g m] at bound
  exact bound.trans close.le

end Kahler
