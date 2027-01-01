module

public import PCF.Equation.Poisson.SpatialPoisson
public import Kahler.JointTrace
import Kahler.ConvexParameter
import Kahler.IntervalLocality
import Kahler.SpatialOperator
import PCF.ShortTime.HeatOrbit

/-! # Joint regularity from the background Laplacian

One scalar normalization per slice removes the full ambiguity. The given
path itself need not be known continuous in time in any topology.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Function Set Filter CoverModel.Stable
open scoped ContDiff Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

local notation "W" => Fin n → ℂ

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
/-- A smooth slice, with no prescription of its additive constant. -/
theorem realizes_smooth {f : X → ℝ} (s : a.SmoothScalar f) :
    ∃ v : E, ⇑(c.scalar (ι v)) = f := by
  have d (i : κ) : ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source :=
    (s i).of_le (by simp)
  let v := c.coordinates.pieces.ofContDiff c.distance c.lower.pos c.lower.lt d
  refine ⟨c.coordinates.equiv.symm v, funext fun x => ?_⟩
  rw [c.scalar_apply,ev,← c.coordinates.ev,c.coordinates.equiv.apply_symm_apply]
  exact c.coordinates.pieces.ev_ofContDiff c.distance c.lower.pos c.lower.lt d x

variable (sol : c.Solvable ν) (sm : c.SmoothGeometry)
  {I : Set ℝ} (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
  {u : ℝ → X → ℝ} (slices : ∀ t ∈ I, a.SmoothScalar (u t))
  (zero : ∀ t ∈ I, (∫ x, u t x ∂c.family.b.probability ν) = 0)
include sol sm cv unique slices zero

theorem joint_of_laplacian
    (reg : ∀ i, ContDiffOn ℝ ∞
      (fun z : ℝ × W => c.family.b.laplacian (u z.1) (a.e i z.2)) (I ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × W => u z.1 (a.e i z.2)) (I ×ˢ (a.e i).source) := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨v,_,evv⟩ := c.coordinates.lift_joint_on c.distance.chartBiLip cv
    (f := fun t => c.family.b.laplacian (u t)) (fun j => (reg j).of_le (by simp))
  let R := (c.meanLap ν).inverse.comp ι
  have eq (t : ℝ) (ht : t ∈ I) : ⇑(c.scalar (ι (R (v t)))) = u t := by
    obtain ⟨w,ew⟩ := c.realizes_smooth (slices t ht)
    have p : c.family.b.Represents c.family.b (c.scalar (ι 0)) := by
      rw [map_zero,map_zero]
      exact c.family.b.represents_self
    have same : R (v t) = w := by
      apply (c.meanLap_invertible ν sol).inverse_apply_eq.mpr
      rw [c.meanLap_apply,c.integral_represents ν c.zero_domain p,ew,zero t ht,zero_smul,add_zero]
      refine c.lower.sep _ _ fun x => ?_
      refine (evv t ht x).trans ?_
      change _ = c.ev x (c.lap 0 w)
      rw [c.lap_zero_apply,ew]
    rw [same,ew]
  apply contDiffOn_prod_of_Icc cv unique
  intro l r lt sub
  have rhs (j : κ) : ContDiffOn ℝ ∞
      (fun z : ℝ × W => c.lower.ev (a.e j z.2) (ι (v z.1))) (Icc l r ×ˢ (a.e j).source) :=
    ((reg j).mono (prod_mono sub Subset.rfl)).congr fun z hz => evv z.1 (sub hz.1) _
  refine (c.coordinates.joint_operator c.distance.chartBiLip lt R
    (c.spatial_meanLap_inverse ν sol sm) rhs i).congr fun z hz => ?_
  exact (congrFun (eq z.1 (sub hz.1)) _).symm

theorem joint_of_hessian
    (reg : ∀ i (j k : Fin n), ContDiffOn ℝ ∞
      (fun z : ℝ × W => a.hessian (u z.1) i z.2 j k) (I ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × W => u z.1 (a.e i z.2)) (I ×ˢ (a.e i).source) :=
  c.joint_of_laplacian ν sol sm cv unique slices zero
    (ComplexCover.Potential.joint_laplacian_of_hessian sm.background
      (fun t ht j => (slices t ht j).of_le (by simp)) reg) i

end PCF.Flow.CoverChart
