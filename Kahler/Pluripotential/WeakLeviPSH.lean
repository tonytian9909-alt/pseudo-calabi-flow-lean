module

public import Kahler.Pluripotential.WeakLeviMollify
public import Kahler.LeviTrace
public import Kahler.Pluripotential.PSHLocalLimit
public import Kahler.MollifyLocal

/-! # From the positive distributional Levi form to harmonic comparison

The cutoff function agrees with the original data on each kernel ball.
Positivity of the distributional Levi form therefore gives a nonnegative
line trace for the convolution on a fixed open neighborhood.
-/
@[expose] public section
namespace Kahler.ContinuousWeakPSHOn
open MeasureTheory Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℝ}

/-- The open neighborhood is chosen before the approximation error. -/
theorem smooth_approximation (h : ContinuousWeakPSHOn ν U u) (op : IsOpen U)
    {K : Set (ι → ℂ)} (ck : IsCompact K) (sub : K ⊆ U) :
    ∃ V : Set (ι → ℂ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ g : (ι → ℂ) → ℝ, ContDiff ℝ ∞ g ∧ ContinuousPSHOn V g ∧
        ∀ x ∈ V, |g x - u x| ≤ ε := by
  obtain ⟨L, _, near, lu, approx⟩ := Mollify.local_approximation ν h.cont op ck sub
  refine ⟨interior L, isOpen_interior, near, interior_subset.trans lu, ?_⟩
  intro ε he
  obtain ⟨b, f, hf, localData, sm, close⟩ := approx ε he
  refine ⟨Mollify.smooth ν b f, sm, ?_, fun x hx => close x (interior_subset hx)⟩
  refine (continuousPSHOn_iff_lineTrace isOpen_interior
    (sm.of_le (by simp)).contDiffOn).mpr fun x hx => ?_
  obtain ⟨room, eq⟩ := localData x (interior_subset hx)
  exact h.lineTrace_smooth_nonneg hf b room eq

theorem psh (h : ContinuousWeakPSHOn ν U u) (op : IsOpen U) : ContinuousPSHOn U u := by
  refine ContinuousPSHOn.of_approx h.cont fun K ck sub ε he => ?_
  obtain ⟨_,_,near,_,approx⟩ := h.smooth_approximation op ck sub
  obtain ⟨g,_,p,close⟩ := approx ε he
  exact ⟨g,p.mono near,fun x hx => close x (near hx)⟩

end Kahler.ContinuousWeakPSHOn
