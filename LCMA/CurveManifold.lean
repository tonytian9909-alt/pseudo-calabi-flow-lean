module

public import LCMA.CurveHolder
public import Kahler.ClosedManifold
public import Kahler.LocalKahler
public import Kahler.RiemannianVolume
public import Kahler.ChartMetric
import Kahler.OriginalScalar
import Kahler.CoverPartition
import Kahler.CoverResolvent
import Kahler.CurveEnergy

/-! # The source estimate in the original complex charts of a compact curve

Only the background has to be Kähler. The variable Hermitian matrix
cancels pointwise, before any norm or integral is taken.
-/
@[expose] public section
namespace LCMA
open Kahler MeasureTheory
open scoped Manifold ContDiff ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ X]
  {g : HermitianField (Fin 1) X}
local notation "A" => ComplexCover.of_manifold (Fin 1) X
local notation "J" => 𝓘(ℝ, (Fin 1 → ℂ))

/-- The linearized equation is tested directly on the original
matrices. Its right hand side alone controls the Hölder seminorm.
The metric distance and probability volume come from g. -/
theorem manifold_curve_holder_l2 (K : g.IsKahler) :
    let b := K.toForm.locallyKahler.potential
    letI := b.chartMetric
    ∃ C : ℝ, 0 < C ∧ ∀ G : HermitianField (Fin 1) X, ∀ v f : X → ℝ,
      ContMDiff J 𝓘(ℝ) 2 v →
      (∀ i z, z ∈ ((A).e i).source →
        (G.coeff i z).det.re / (g.coeff i z).det.re *
          ((G.coeff i z)⁻¹ * (A).hessian v i z).trace.re = f ((A).e i z)) →
      Continuous f ∧ (∫ x, f x ∂b.riemannianProbability) = 0 ∧
      HolderBound (1/2) (C * Real.sqrt (∫ x, (f x)^2 ∂b.riemannianProbability)) v := by
  intro b
  let := b.chartMetric
  let h := K.toForm.locallyKahler
  obtain ⟨C,hC,cap⟩ := curve_poisson_holder_l2 volume (Fintype.card_fin 1) b.chartMetric_background
  refine ⟨C,hC,fun G v f hv eq => ?_⟩
  have reg : (A).Twice v := ComplexCover.regular_of_contMDiff (by simp) hv
  have lap : b.laplacian v = f := by
    funext x
    obtain ⟨i,z,hz,rfl⟩ : ∃ i z, z ∈ ((A).e i).source ∧ (A).e i z = x :=
      ⟨_,_,(A).point_mem x,(A).point_eq x⟩
    rw [← eq i z hz, h.laplacian_chart (H := g.toForm) (u := b)
      (fun _ _ hy => h.metric hy) reg hz]
    change ((g.coeff i z)⁻¹ * _).trace.re = _
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (G.coeff i z)⁻¹, div_mul_eq_mul_div,
      eq_div_iff (Complex.pos_iff.mp (g.coeff_posDef hz).det_pos).1.ne', mul_comm,
      MatrixCalculus.det_mul_trace_inv_subsingleton (g.coeff_posDef hz).det_pos,
      MatrixCalculus.det_mul_trace_inv_subsingleton (G.coeff_posDef hz).det_pos]
  rw [← lap, ← b.probability_eq_riemannian volume]
  have reg' : h.atlas.Twice v := fun i => (reg (h.old i)).mono fun _ hz => h.mem hz
  exact ⟨b.continuous_laplacian reg',b.mean_lap h.atlas.cutoffs volume reg',cap v reg'⟩

end LCMA
