module

public import PCF.Equation.CurvaturePath
public import PCF.Equation.SmoothEnergyPath
public import Kahler.MetricShift

/-! # Passing from any smooth solution of (6.4) to the zero-energy gauge

The change in velocity is a spatial constant. Its Laplacian vanishes,
while the change in the Aubin–Mabuchi energy is exactly the time function
subtracted from the potential.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ} {d : ℝ → ℝ}

theorem CurvatureAt.shift {I : Set ℝ} {t m : ℝ} {u : a.Potential} {v : X → ℝ}
    (h : CurvatureAt b ν U t I u v) (hd : HasDerivWithinAt d m I t) :
    CurvatureAt b ν (fun s x => U s x - d s) t I (u.shift (d t)) (fun x => v x - m) where
  represented := h.represented.shift _
  regular i := (h.regular i).sub contDiffOn_const
  poisson x := by rw [u.shift_laplacian, u.shift_scalarCurvature, h.poisson]
  velocity x := (h.velocity x).sub hd

variable {I : Set ℝ}

theorem CurvaturePath.shift (h : CurvaturePath b ν U I) (hd : ContDiffOn ℝ ∞ d I) :
    CurvaturePath b ν (fun s x => U s x - d s) I where
  smooth i := (h.smooth i).sub (hd.comp contDiffOn_fst fun _ hz => hz.1)
  equation t ht := by
    obtain ⟨u,v,e⟩ := h.equation t ht
    exact ⟨_,_,e.shift ((hd.differentiableOn (by simp) t ht).hasDerivWithinAt)⟩

variable [CompactSpace X] [Nonempty X]
  {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F}

/-- The smoothness of the time shift is derived, also at the initial endpoint.
The resulting normalized path has exactly the original complex Hessian. -/
theorem CurvaturePath.normalize (c : CoverChart H a ι) (h : CurvaturePath c.family.b ν U I)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I) :
    ∃ d : ℝ → ℝ, ContDiffOn ℝ ∞ d I ∧
      CurvaturePath c.family.b ν (fun s x => U s x - d s) I ∧
      EnergyLevel c.family.b ν (fun s x => U s x - d s) I 0 := by
  obtain ⟨u,v,eq⟩ := h.representatives
  have rep := fun t ht => (eq t ht).represented
  let d := fun t => c.family.b.aubinMabuchi ν (u t) (U t)
  have sm : ContDiffOn ℝ ∞ d I := c.smooth_energy_path_on ν cv unique rep h.smooth
  refine ⟨d,sm,h.shift sm,?_⟩
  intro t ht z hz
  have p := rep t ht
  have same := hz.zero_of_same (p.shift (d t))
  exact (same.aubinMabuchi_eq_of_zero c.family.b ν _).trans
    ((p.aubinMabuchi_shift a.cutoffs ν (d t)).trans (sub_self _))

end PCF.Flow
