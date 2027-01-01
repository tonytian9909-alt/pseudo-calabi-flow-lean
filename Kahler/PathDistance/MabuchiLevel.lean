module

public import Kahler.PathDistance.MabuchiSpeed

/-! # Paths in the zero-energy slice

The energy constraint is used on the closed interval. On the open
interval, differentiating it identifies the projected velocity with
the velocity of the original path.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]

def LevelZero (p : b.DarvasPath ν) : Prop := ∀ t ∈ Icc (0:ℝ) 1, p.energy t = 0

variable {p : b.DarvasPath ν}

omit [CompactSpace X] [Nonempty X] in
theorem LevelZero.normalized_eq (hp : p.LevelZero) {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.normalized t = p.φ t := by
  ext x
  rw [normalized,hp t ht,sub_zero]

theorem LevelZero.mean_zero (hp : p.LevelZero) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (∫ x, p.velocity t x ∂(p.u t).probability ν) = 0 := by
  apply (p.energy_deriv ht).unique
  exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem ht).mono fun s hs => hp s (Ioo_subset_Icc_self hs))

theorem LevelZero.centered_eq (hp : p.LevelZero) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p.centeredVelocity t = p.velocity t := by
  ext x
  rw [centeredVelocity,hp.mean_zero ht,sub_zero]

end Kahler.ComplexCover.Potential.DarvasPath
