module

public import PCF.Equation.Poisson.CanonicalKernel
public import Kahler.Parabolic.ParabolicElliptic
public import Kahler.HolderSpaces.LittleBounds
public import Kahler.PoissonSchauder
import PCF.Equation.Poisson.AnchoredLaplacian
import PCF.ShortTime.HeatOrbit

/-! # Fixed-background Schauder estimate on the zero-mean slice

Only an a priori estimate for existing zero-initial linear heat paths
is used. Compact inclusion and the kernel calculation give coercivity.
Neither heat solvability nor an inverse on arbitrary right hand sides
is needed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The estimate constant includes both changes of Banach coordinates.
The coercivity constant is fixed before the test function is chosen. -/
theorem background_coercive (est : Parabolic.Apriori ι (c.lap 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : E,
      (∫ x, c.scalar (ι v) x ∂c.family.b.probability ν) = 0 →
      ‖c.coordinates.equiv v‖ ≤ L * ‖c.lower.equiv (c.lap 0 v)‖ := by
  let := c.completeStrong
  let m := ((c.integralAt ν 0).comp c.scalar).comp ι
  have ker (v : E) (zero : c.lap 0 v = 0) (mean : m v = 0) : v = 0 := by
    obtain ⟨k,hk⟩ := c.lap_kernel ν c.zero_domain v 0 (by rw [zero_smul,zero])
    have unit : m c.unit = 1 := by
      change c.integralAt ν 0 (c.scalar (ι c.unit)) = 1
      rw [c.scalar_unit,c.integral_one ν c.zero_domain]
    rw [hk,map_smul,unit,smul_eq_mul,mul_one] at mean
    rw [hk,mean,zero_smul]
  obtain ⟨A,hA,cap⟩ := est.elliptic_of_compact c.compact_inclusion m ker
  let J := c.coordinates.equiv.toContinuousLinearMap
  let W := c.lower.equiv.symm.toContinuousLinearMap
  refine ⟨‖J‖ * (A * ‖W‖),mul_nonneg (norm_nonneg J) (mul_nonneg hA.le (norm_nonneg W)),?_⟩
  intro v mean
  have rep : c.family.b.Represents c.family.b (c.scalar (ι 0)) := by
    rw [map_zero,map_zero]
    exact c.family.b.represents_self
  have z : m v = 0 := (c.integral_represents ν c.zero_domain rep _).trans mean
  have low : ‖c.lap 0 v‖ ≤ ‖W‖ * ‖c.lower.equiv (c.lap 0 v)‖ := by
    have eq : W (c.lower.equiv (c.lap 0 v)) = c.lap 0 v := c.lower.equiv.symm_apply_apply _
    exact (congrArg norm eq.symm).trans_le (W.le_opNorm _)
  rw [mul_assoc,mul_assoc]
  exact (J.le_opNorm v).trans (mul_le_mul_of_nonneg_left
    ((cap v z).trans (mul_le_mul_of_nonneg_left low hA.le)) (norm_nonneg J))

/-- The Hölder seminorm is read from the existing Laplacian of a C³
function. No membership assertion for arbitrary big Hölder data occurs. -/
theorem holderNorm_of_laplacian (est : Parabolic.Apriori ι (c.lap 0)) :
    c.family.b.PoissonSchauder ν c.lower.β c.distance.chartBiLip c.coordinates.pieces := by
  obtain ⟨L,hL,cap⟩ := c.background_coercive ν est
  refine ⟨L,hL,?_⟩
  intro φ reg zero C hC size diff
  let w := c.coordinates.pieces.ofChartBiLip c.distance.chartBiLip c.lower.pos c.lower.lt reg
  let v := c.coordinates.equiv.symm w
  have same : c.coordinates.equiv v = w := c.coordinates.equiv.apply_symm_apply _
  have evv : ⇑(c.scalar (ι v)) = φ := by
    funext x
    rw [c.scalar_apply,ev,← c.coordinates.ev,same]
    rfl
  have mean : (∫ x, c.scalar (ι v) x ∂c.family.b.probability ν) = 0 := by
    rwa [evv]
  let f := c.lower.equiv (c.lap 0 v)
  have atPoint (x : X) : Little.ev x f = c.family.b.laplacian φ x := by
    change c.ev x (c.lap 0 v) = _
    rw [c.lap_zero_apply,evv]
  have bound : ‖f‖ ≤ C := by
    rw [Little.norm_le_iff_bounds _ hC]
    simp only [atPoint,Real.norm_eq_abs]
    exact ⟨size,diff⟩
  rw [ComplexCover.Partition.holderNorm_eq _ _ _ c.lower.pos c.lower.lt]
  change ‖w‖ ≤ _
  rw [← same]
  exact (cap v mean).trans (mul_le_mul_of_nonneg_left bound hL)

end PCF.Flow.CoverChart
