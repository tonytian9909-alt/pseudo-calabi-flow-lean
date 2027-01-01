module

public import Kahler.Energy.CoverAubinCocycle
import Kahler.CoverKernel
import Kahler.ChartMetric
import Mathlib.Tactic.NormNum

/-! # Rigidity of potentials with equal metrics

On a compact connected cover the only harmonic real functions are constants.
The Aubin–Mabuchi cocycle computes this constant for a pair of potentials.
All chartwise metric equalities are required only on the chart sources.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include ν in
/-- Green's identity forces the gradient to vanish. Connectedness supplies chart
chains without any relation between the ambient metric and the Kähler metric. -/
theorem constant_of_laplacian_eq_zero (u : a.Potential) {f : M → ℝ} (hf : a.Twice f)
    (lap : ∀ x, u.laplacian f x = 0) (x y : M) : f x = f y := by
  have c := u.continuous_length (f := f) (fun i => (hf i).of_le (by norm_num))
  have zero : ∀ z, u.length f z = 0 := by
    apply (u.integral_sq_zero ν c).mp
    rw [u.energy_lap a.cutoffs ν hf]
    simp [lap]
  have bound := u.test_distance_bound u.linked hf (le_refl (0 : ℝ))
    (fun z => by rw [zero, mul_zero]) x y
  rw [zero_mul] at bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

/-- The additive constant is exactly the signed difference of energies
computed at the common reference potential. -/
theorem Represents.sub_eq_of_metric_eq (p : b.Represents u φ) (q : b.Represents v ψ)
    (eq : ∀ i y, y ∈ (a.e i).source → u.metric i y = v.metric i y) (x : M) :
    φ x - ψ x = b.aubinMabuchi ν u φ - b.aubinMabuchi ν v ψ := by
  have diff := q.diff p
  have lap (z : M) : v.laplacian (φ - ψ) z = 0 := by
    rw [Potential.laplacian, chartLap, diff.gram (a.point_mem z),
      eq _ _ (a.point_mem z), sub_self]
    simp
  have constant : φ - ψ = fun _ => φ x - ψ x :=
    funext fun y => v.constant_of_laplacian_eq_zero ν diff.twice lap y x
  rw [q.aubinMabuchi_cocycle a.cutoffs ν p, constant]
  simp [aubinMabuchi, segmentMean, integral_const, probReal_univ]

theorem Represents.eq_of_metric_eq_of_aubinMabuchi_eq
    (p : b.Represents u φ) (q : b.Represents v ψ)
    (eq : ∀ i y, y ∈ (a.e i).source → u.metric i y = v.metric i y)
    (energy : b.aubinMabuchi ν u φ = b.aubinMabuchi ν v ψ) : φ = ψ := by
  funext x
  exact sub_eq_zero.mp ((p.sub_eq_of_metric_eq ν q eq x).trans (sub_eq_zero.mpr energy))

end Kahler.ComplexCover.Potential
