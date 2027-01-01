module

public import Kahler.TraceRange
public import Kahler.TraceSymmetry
public import Kahler.CenteredOperator
public import Kahler.SymmetricResolvent

/-! # The mean-zero inverse of a continuous complex trace

The equation is in distribution form with the sign Δρ = η. The
measure is normalized before defining either side. Symmetry and
density give uniqueness in the entire centered L² space.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
  [MetricSpace X] {a : ComplexCover ι κ X} {G : a.Form}

/-- The contraction is a continuous scalar even for a C⁰ metric. -/
def Positive.contract (hp : G.Positive) (T : a.Form) : a.Test4 →ₗ[ℝ] C(X,ℝ) where
  toFun z := ⟨_, hp.continuous_pair T (testHess z)⟩
  map_add' z w := by
    ext x
    simpa only [one_smul, one_mul] using! G.pair_test_linear T z w 1 1 x
  map_smul' s z := by
    ext x
    simpa only [zero_smul, add_zero, zero_mul] using! G.pair_test_linear T z z s 0 x

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (hp : G.Positive) (idn : G.TraceIdentities μ)
local notation "H" => (centeredL2 μ)

/-- The trace already has zero average. No centering error is introduced. -/
def TraceIdentities.operator (idn : G.TraceIdentities μ) (hp : G.Positive) :
    a.Test4 →ₗ[ℝ] H :=
  ((ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (hp.contract G)).codRestrict
    (centeredL2 μ).toSubmodule fun z => (mem_centeredL2 μ).mpr
      ((integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        (hp.contract G z))).trans (idn z).1)

theorem TraceIdentities.operator_ae (z : a.Test4) :
    (idn.operator hp z).val =ᵐ[μ] G.traceTest z :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (hp.contract G z)

theorem TraceIdentities.operator_norm_sq (z : a.Test4) :
    ‖idn.operator hp z‖ ^ 2 = ∫ x, (G.traceTest z x)^2 ∂μ :=
  norm_sq_centeredL2 _ (idn.operator_ae hp z)

theorem TraceIdentities.dense (hd : G.DenseTrace μ) : DenseRange (idn.operator hp) := by
  intro η
  obtain ⟨z,f,eq,lim⟩ := hd η.val ((mem_centeredL2 μ).mp η.property)
  apply closure_subtype.mpr
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun j => ?_)
  exact ⟨_,⟨z j,rfl⟩,Lp.ext ((idn.operator_ae hp (z j)).trans (eq j).symm)⟩

variable {hp idn}

omit [DecidableEq ι] in
private theorem test_inner (η : H) (z : a.Test4) :
    ⟪η, a.centeredTestL2 μ z⟫ = ∫ x, z.val x * η.val x ∂μ := by
  change ⟪η, centerL2 μ (a.test4ToLp μ 2 z)⟫ = _
  rw [inner_centerL2,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_test4ToLp μ 2 z] with x hx
  rw [Real.inner_apply,hx,mul_comm]

theorem TraceIdentities.inner_operator (idn : G.TraceIdentities μ) (hp : G.Positive)
    (ρ : H) (z : a.Test4) :
    ⟪idn.operator hp z, ρ⟫ = ∫ x, ρ.val x * G.traceTest z x ∂μ := by
  change ⟪(idn.operator hp z).val, ρ.val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [idn.operator_ae hp z] with x hx
  rw [Real.inner_apply,hx,mul_comm]

theorem TraceIdentities.inner_test (idn : G.TraceIdentities μ) (hp : G.Positive)
    (z w : a.Test4) :
    ⟪idn.operator hp z, a.centeredTestL2 μ w⟫ = ∫ x, w.val x * G.traceTest z x ∂μ := by
  rw [test_inner]
  apply integral_congr_ae
  filter_upwards [idn.operator_ae hp z] with x hx
  rw [hx]

/-- Weak equation on all spatial tests, without a priori derivative assumptions. -/
def WeakPoisson (G : a.Form) (μ : Measure X) [IsProbabilityMeasure μ]
    (η ρ : ↥(centeredL2 μ)) : Prop :=
  ∀ z : a.Test4, (∫ x, ρ.val x * G.traceTest z x ∂μ) = ∫ x, z.val x * η.val x ∂μ

theorem TraceIdentities.weak_iff (idn : G.TraceIdentities μ) (hp : G.Positive) (η ρ : H) :
    G.WeakPoisson μ η ρ ↔ ∀ z, ⟪idn.operator hp z, ρ⟫ = ⟪a.centeredTestL2 μ z, η⟫ := by
  apply forall_congr'
  intro z
  rw [idn.inner_operator hp, real_inner_comm η, test_inner]

theorem DenseTrace.unique (hd : G.DenseTrace μ) (idn : G.TraceIdentities μ)
    (hp : G.Positive) {η ρ σ : H} (u : G.WeakPoisson μ η ρ) (v : G.WeakPoisson μ η σ) :
    ρ = σ :=
  weak_solution_unique (idn.dense hp hd) ((idn.weak_iff hp _ _).mp u)
    ((idn.weak_iff hp _ _).mp v)

/-- Inverse of the trace with the same Poincaré constant. -/
theorem DenseTrace.inverse (hd : G.DenseTrace μ) (idn : G.TraceIdentities μ)
    (hp : G.Positive) (symm : G.TraceSymmetry μ) {A : ℝ} (ha : 0 ≤ A)
    (pi : G.TracePoincare μ A) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ A ∧ IsSelfAdjoint R ∧
      (∀ η, G.WeakPoisson μ η (R η)) ∧
      ∀ z, R (idn.operator hp z) = a.centeredTestL2 μ z := by
  have bound (z : a.Test4) : ‖a.centeredTestL2 μ z‖ ≤ A * ‖idn.operator hp z‖ := by
    have h := pi z
    rw [← norm_sq_centeredL2 μ (a.centeredTestL2_ae μ z),
      ← idn.operator_norm_sq hp z, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have green (z w : a.Test4) : ⟪idn.operator hp z, a.centeredTestL2 μ w⟫ =
      ⟪a.centeredTestL2 μ z, idn.operator hp w⟫ := by
    rw [real_inner_comm (idn.operator hp w), idn.inner_test hp, idn.inner_test hp,
      symm w z]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  obtain ⟨R,norm,weak,act,adj,_⟩ := symmetric_inverse (idn.operator hp) (a.centeredTestL2 μ)
    ha bound green (idn.dense hp hd)
  exact ⟨R,norm,adj,fun η => (idn.weak_iff hp _ _).mpr (weak η),act⟩

end Kahler.ComplexCover.Form
