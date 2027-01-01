module

public import Kahler.DirichletCompletion
public import LCMA.TraceError

/-! # Variational and transposed equations for the LCMA resolvent

A source in the dual of the energy completion need not have an L²
representative. For a potential of finite energy the dual source is the
Dirichlet pairing against the potential. Test density identifies its
variational solution with the error already used in the L² estimates.
-/

@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

local notation "V" => EnergyCore.Space (b.dirichletCore w ν g)
local notation "j" => EnergyCore.inclusion (b.dirichletCore w ν g)
local notation "T" => EnergyCore.ofTest (b.dirichletCore w ν g)

/-- Weak Laplacian with integrable source in moving volume. The integral
only needs to be evaluated against the smooth test core. -/
def VariationalLaplacian (u : V) (f : X → ℝ) : Prop :=
  Integrable f (g.val.probability ν) ∧
    ∀ ξ : a.Test, shiftedEnergy j 0 u (T ξ) = -(∫ x, ξ.val x * f x ∂g.val.probability ν)

theorem energy_test (u : V) (ξ : a.Test) :
    shiftedEnergy j 0 u (T ξ) = -(∫ x, j u x * g.val.laplacian ξ.val x ∂g.val.probability ν) := by
  rw [b.shiftedEnergy_test, zero_mul, zero_sub]
  change -distributionL ν g (j u) ξ = _
  rw [distributionL_apply, ← b.energy_volume w ν g, MovingSlice.integral_volume]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [Potential.energyFamily]; ring

theorem variationalLaplacian_iff (u : V) (f : X → ℝ) :
    VariationalLaplacian w ν u f ↔ TestedLaplacian ν g (j u) f := by
  simp only [VariationalLaplacian, energy_test, neg_inj]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.integrable,h.equation⟩⟩

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "R" => l2Resolvent w ν p ht

/-- For every L² datum the transposed resolvent has a representative in
the Dirichlet space. The mass term and the source carry the same t⁻¹. -/
theorem variationalResolvent (f : H) :
    ∃! y : V, (∀ v : V, shiftedEnergy j t⁻¹ y v = t⁻¹ * ⟪f, j v⟫) ∧
      j y = R f := by
  let F : V →L[ℝ] ℝ := t⁻¹ • (innerSL ℝ f).comp j
  obtain ⟨y, sol, unique⟩ := existsUnique_shiftedEnergy j (b.dirichletCore w ν g).inclusion_norm
    (inv_pos.mpr ht) F
  refine ⟨y, ⟨sol, ?_⟩, fun z h => unique z h.1⟩
  apply (weakApprox_iff_eq w ν p ht).mp
  intro ξ
  have e : shiftedEnergy j t⁻¹ y (T ξ) = t⁻¹ * ⟪f, j (T ξ)⟫ := sol _
  rw [b.shiftedEnergy_test, EnergyCore.inclusion_ofTest] at e
  change _ = t⁻¹ * ⟪f, b.testL2 ν ξ⟫ at e
  rw [real_inner_comm (b.testL2 ν ξ)] at e
  rw [b.shiftedL2_apply, inner_sub_left, real_inner_smul_left]
  simpa only [mul_sub, mul_inv_cancel_left₀ ht.ne'] using congrArg (t * ·) e

/-- Identification on all energy tests, in both directions. -/
theorem variationalError_iff (u z : V) :
    (∀ v : V, shiftedEnergy j t⁻¹ z v = shiftedEnergy j 0 u v) ↔
      j z = j u - R (j u) := by
  rw [← l2Resolvent_error_iff w ν p ht, LinearMap.ext_iff]
  have test (ξ : a.Test) :
      shiftedEnergy j t⁻¹ z (T ξ) = shiftedEnergy j 0 u (T ξ) ↔
        (t⁻¹ • testPairing b ν (j z) - distributionL ν g (j z)) ξ =
          (-distributionL ν g (j u)) ξ := by
    rw [b.shiftedEnergy_test, b.shiftedEnergy_test, zero_mul, zero_sub]
    rfl
  refine ⟨fun h ξ => (test ξ).mp (h _), fun h v => ?_⟩
  exact isClosed_property (b.dirichletCore w ν g).denseRange_ofTest
    (isClosed_eq (shiftedEnergy j t⁻¹ z).continuous (shiftedEnergy j 0 u).continuous)
    (fun ξ => (test ξ).mpr (h ξ)) v

/-- Definition 1.3 in the continuous energy dual. -/
theorem variationalError (u : V) :
    ∃! z : V, (∀ v : V, shiftedEnergy j t⁻¹ z v = shiftedEnergy j 0 u v) ∧
      j z = j u - R (j u) ∧
      eLpNorm (⇑(j z)) ∞ (b.probability ν) = essentialError w ν p ht (j u) := by
  obtain ⟨z, sol, _⟩ := existsUnique_shiftedEnergy j (b.dirichletCore w ν g).inclusion_norm
    (inv_pos.mpr ht) (shiftedEnergy j 0 u)
  have eq := (variationalError_iff w ν p ht u z).mp sol
  refine ⟨z, ⟨sol, eq, ?_⟩, fun y h => ?_⟩
  · rw [eq]
    rfl
  · exact (b.dirichletCore w ν g).inclusion_injective (h.2.1.trans eq.symm)

end LCMA
