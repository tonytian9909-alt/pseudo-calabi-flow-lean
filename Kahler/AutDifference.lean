module

public import Kahler.FormPullback
public import Kahler.FormTraceRegular
public import Kahler.ClassAction
import Kahler.AutClassCharts

/-! # The difference between a pulled-back Kähler form and the reference form

Pointwise holomorphicity and nonsingularity suffice for the local
construction. Preservation of the class is equivalent to a single smooth
global real primitive for the difference, with no gauge condition.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix ComplexCoordinates MatrixCalculus
open scoped ContDiff Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M} (b : a.Potential)

variable (d : a.MapsHolomorphically σ)

/-- The sign is chosen so that adding its primitive to the reference
potential gives the metric pulled back by σ. -/
def pullDifference : a.Form :=
  ((Form.metric b).pullback d).diff (Form.metric b)

theorem pullDifference_coeff {i j : κ} {y : ι → ℂ}
    (hi : y ∈ (a.e i).source) (hj : σ (a.e i y) ∈ (a.e j).target) :
    (b.pullDifference d).coeff i y =
      jac (a.inCharts σ i j) y * b.metric j (a.inCharts σ i j y) * (jac (a.inCharts σ i j) y)ᴴ -
        b.metric i y :=
  congrArg (· - b.metric i y) ((Form.metric b).pullback_coeff d hi hj)

theorem pullDifference_localGram (hb : b.Smooth) :
    a.LocalGram (b.pullDifference d).coeff :=
  let h := (Form.locallyKahler_metric hb).primitive
  (h.pullback d).diff h

theorem pullDifference_smooth (hb : b.Smooth) :
    a.SmoothScalar (b.formTrace (b.pullDifference d)) :=
  b.smooth_formTrace hb (b.pullDifference_localGram d hb).smooth

theorem pullDifference_twice (hb : b.Smooth) :
    a.Twice (b.formTrace (b.pullDifference d)) :=
  fun i => (b.pullDifference_smooth d hb i).of_le (by simp)

theorem preservesClass_of_hessian {φ : M → ℝ} (hφ : a.SmoothScalar φ)
    (heq : ∀ i y, y ∈ (a.e i).source → a.hessian φ i y = (b.pullDifference d).coeff i y) :
    b.PreservesClass σ := by
  apply preservesClass_of_local d hφ
  intro x
  obtain ⟨i,hi⟩ := a.covers x
  obtain ⟨j,hj⟩ := a.covers (σ x)
  have ht : σ (a.e i ((a.e i).symm x)) ∈ (a.e j).target := by
    rw [(a.e i).right_inv hi]
    exact hj
  have e : a.inCharts σ i j ((a.e i).symm x) = (a.e j).symm (σ x) :=
    congrArg ((a.e j).symm ∘ σ) ((a.e i).right_inv hi)
  have hy := (a.e i).map_target hi
  refine ⟨i,j,hi,hj,?_⟩
  rw [heq i _ hy, b.pullDifference_coeff d hy ht, add_sub_cancel, e]

theorem preservesClass_iff_hessian :
    b.PreservesClass σ ↔ ∃ φ, a.SmoothScalar φ ∧
      ∀ i y, y ∈ (a.e i).source → a.hessian φ i y = (b.pullDifference d).coeff i y := by
  refine ⟨?_, fun ⟨_,s,h⟩ => b.preservesClass_of_hessian d s h⟩
  rintro ⟨u,φ,s,rep,p⟩
  refine ⟨φ,s,fun i y hi => ?_⟩
  obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
  rw [hessian, rep.gram hi, p hi hj, b.pullDifference_coeff d hi hj]

end Kahler.ComplexCover.Potential
