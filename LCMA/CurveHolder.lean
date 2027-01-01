module

public import LCMA.SurfaceEmbedding
public import Kahler.ChartDistance
import Kahler.Sobolev.SurfaceCentered
import Kahler.PoissonVariance
import Kahler.BackgroundConnected
import Kahler.ChartBiLip
import Kahler.CoverShift
import Kahler.CoverPartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A source-only estimate on compact curves

The weighted Laplacian of any metric is the fixed background
Laplacian. Subtracting the fixed mean and using Poincaré removes the
lower order term in the elliptic estimate. The resulting Hölder
seminorm is independent of the choice of additive constant.
-/
@[expose] public section
namespace LCMA
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The two fixed estimates of §5.2 on a curve follow from the
background geometry. In particular the embedding is internal. -/
theorem surface_analysis (one : Fintype.card ι = 1) (hd : b.BackgroundDistance) :
    SurfaceAnalysis b (b.probability ν) := by
  let := hd.connected
  have s := (b.curve_estimates one a.cutoffs ν).2
  have embed : SurfaceEmbedding b ν :=
    SurfaceEmbedding.of_sobolev (w := a.cutoffs) one hd.chartBiLip (by rwa [one])
  exact embed.analysis a.cutoffs

/-- Poincaré removes the zeroth order term without imposing a gauge. -/
theorem curve_poisson_holder_l2 (one : Fintype.card ι = 1) (hd : b.BackgroundDistance) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : X → ℝ, a.Twice v →
      HolderBound (1/2) (C * Real.sqrt (∫ x,
        (b.laplacian v x)^2 ∂b.probability ν)) v := by
  let := hd.connected
  obtain ⟨P,hP,pi⟩ := (b.curve_estimates one a.cutoffs ν).1.bounded 0
  obtain ⟨W,E,S,hE,hS,elliptic,embed⟩ := surface_analysis ν one hd
  refine ⟨S * (E * (P+1)),by positivity,fun v hv x y => ?_⟩
  let m := ∫ z, v z ∂b.probability ν
  have reg : a.Twice (fun z => v z - m) := fun i => (hv i).sub contDiffOn_const
  have lap := elliptic _ reg
  rw [b.laplacian_sub_const] at lap
  have cap := b.poisson_variance_le a.cutoffs ν hP
    (pi b.origin fun z => (b.origin_log a.cutoffs ν z).le) hv
  have holder := embed _ reg x y
  rw [sub_sub_sub_cancel_right] at holder
  refine holder.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  refine (mul_le_mul_of_nonneg_left (lap.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left cap _) hE.le)) hS.le).trans_eq ?_
  ring

/-- The constant is chosen before the metric and the test. The source
uses the determinant ratio, and the L² norm uses the background
probability measure. No mean condition on v or bound on u is needed. -/
theorem curve_holder_l2 (one : Fintype.card ι = 1) (hd : b.BackgroundDistance) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : a.Potential, ∀ v : X → ℝ, a.Twice v →
      HolderBound (1/2) (C * Real.sqrt (∫ x,
        (Real.exp (b.ratio u x) * u.laplacian v x)^2 ∂b.probability ν)) v := by
  obtain ⟨C,hC,cap⟩ := curve_poisson_holder_l2 ν one hd
  refine ⟨C,hC,fun u v hv => ?_⟩
  simp_rw [TraceOne.laplacian b u one hv]
  exact cap v hv

end LCMA
