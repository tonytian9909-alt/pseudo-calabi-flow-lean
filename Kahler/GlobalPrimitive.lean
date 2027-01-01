module

public import Kahler.BackgroundPoisson
public import Kahler.Dbar.DolbeaultStokes
public import Kahler.CoverShrink
public import Kahler.CoverPartition
public import Kahler.PluriharmonicSmooth
public import Kahler.PrimitiveRigidity
public import Kahler.PrimitiveVariation

/-! # Recover a global real potential from a scalar Poisson equation

Holomorphic jumps are needed only on a shrinking of the cover. Stokes
and variation give the two intersection identities there. Solve once on
the original background and compare on the shrinking. The zero primitive
part is detected in volume, before any regularity upgrade of the solution.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {T : a.Form}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem Form.DolbeaultPrimitive.hessian_eq (p : T.DolbeaultPrimitive)
    (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {v : M → ℝ} (hv : a.Twice v) (eq : ∀ x, b.laplacian v x = b.formTrace T x) :
    ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y := by
  have z := b.integral_trace_sq_sub_contraction_zero ν p.locallyHessian
    (fun k => p.integral_trace k a.cutoffs ν)
  exact b.hessian_eq_of_trace_integral a.cutoffs ν p.locallyHessian hv eq z

theorem Potential.ClassicalPoisson.global_potential (solve : b.ClassicalPoisson ν)
    (hb : b.Smooth) (hT : a.LocalGram T.coeff)
    (r : a.Shrink) (p : (r.pullForm T).DolbeaultPrimitive) :
    ∃ v : M → ℝ, a.SmoothScalar v ∧
      ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y := by
  have mean := p.integral_trace (r.pull b) r.atlas.cutoffs ν
  rw [r.volume b ν, r.formTrace b T] at mean
  have zero : (∫ x, b.formTrace T x ∂b.probability ν) = 0 := by
    rw [Potential.probability,integral_smul_measure,mean,smul_zero]
  have smooth := b.smooth_formTrace (T := T) hb hT.smooth
  obtain ⟨v,hv,eq⟩ := solve (b.formTrace T) (fun i => (smooth i).of_le (by simp)) zero
  have he := r.hessian_eq hv T (p.hessian_eq (r.pull b) ν (r.twice hv)
    (by rw [r.laplacian b hv,r.formTrace b T]; exact eq))
  exact ⟨v,hT.smooth_potential (f := fun i => v ∘ a.e i) hv (fun i _ hy => he i _ hy),he⟩

end Kahler.ComplexCover
