module

public import Kahler.Heat.CylinderGeometry
public import Kahler.Heat.CylinderOperators
public import Kahler.Heat.CylinderBallMass
public import Kahler.ProductGeometry.ProductRicciBound
import Kahler.EmbeddedVolume
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Li–Schoen on compact cylinders with boundary

Take p = R = 1 and τ = 1/4 in Theorem 2.1. The reference uses the
induced metric on a compact connected manifold with nonempty boundary,
the distance to both faces and the unnormalized volume. The reference bounds the inner supremum by an average. We verify
the actual ball mass is positive before clearing its denominator.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))
local notation "F" => (E × EuclideanSpace ℝ (Fin 1))

/-- The model dimension of the manifold with boundary, less one. -/
theorem cylinder_dimension_sub_one (ι : Type*) [Fintype ι] :
    (Module.finrank ℝ ((ι → ℂ) × EuclideanSpace ℝ (Fin 1)) : ℝ) - 1 =
      2 * Fintype.card ι := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

/-- Li–Schoen, Acta Math. 153 (1984), Theorems 1.1 and 2.1, pp. 282, 287.
The constant precedes the metric, lower bound, interval and test. The
caller supplies the Borel volume, its interior densities and zero boundary
mass before specifying the center. -/
def LiSchoen (a : ComplexCover ι κ X) : Prop :=
  letI := a.realAtlas
  letI := a.realAtlas_smooth
  BorelSpace X → Countable κ → 0 < Fintype.card ι →
  ∃ A : ℝ, 0 < A ∧ ∀ k : a.Potential, ∀ l H : ℝ, ∀ hl : 0 < l, 0 ≤ H →
    letI := k.productTangentMetric hl
    letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
      k.metricRegular_two.product hl
    ∀ u v : ℝ, ∀ huv : u < v,
      letI : Fact (u < v) := ⟨huv⟩
      letI := Cylinder.tangentMetric J (M := X) (u := u) (v := v)
      let edge := (C).boundary (X × Icc u v)
      let incl := Cylinder.inclusion (M := X) (u := u) (v := v)
      let full := Cylinder.mfderiv_inclusion_bijective J (M := X) (u := u) (v := v)
      CompactSpace (X × Icc u v) → ConnectedSpace (X × Icc u v) → edge.Nonempty →
      IsContMDiffRiemannianBundle C ∞ F (fun p : X × Icc u v => TangentSpace C p) →
      Domain.RicciLower C P incl full (((Module.finrank ℝ F : ℝ) - 1) * H) →
      ∀ μ : Measure (X × Icc u v), k.IsCylinderVolume u v hl μ → μ edge = 0 →
      ∀ z : X × Icc u v, (∀ q ∈ edge, 5 ≤ riemannianEDist C z q) →
      let B := {q | riemannianEDist C z q < 1}
      0 < μ.real B →
      ∀ W : X × Icc u v → ℝ, ContMDiff C 𝓘(ℝ) 2 W → IntegrableOn W B μ →
        (∀ p ∈ B, 0 ≤ W p) → (∀ p ∈ B, 0 ≤ k.cylinderLaplacian hl W p) →
        sSup (W '' {x | riemannianEDist C z x < ENNReal.ofReal (1 - 1/4)}) ≤
          (1/4:ℝ) ^ (-(A * (1+Real.sqrt H))) * (μ.real B)⁻¹ * ∫ p in B, W p ∂μ

variable [Countable κ] [CompactSpace X] [ConnectedSpace X]
  {a : ComplexCover ι κ X}

open Potential in
/-- Return the estimate to the open product. The half-width six
is fixed before choosing a scale. The same constant works at all scales. -/
theorem LiSchoen.at_center (ls : a.LiSchoen) (hn : 0 < Fintype.card ι) :
    letI := a.realAtlas
    ∃ A : ℝ, 0 < A ∧ ∀ k : a.Potential, k.Smooth →
      ∀ l H : ℝ, ∀ hl : 0 < l, 0 ≤ H →
      k.ProductRealRicciLower hl (2 * Fintype.card ι * H) →
      ∀ y : X, let B := productUnitBall (fun x => l * k.chartDistance y x)
      ∀ V : X × ℝ → ℝ, ContMDiff P 𝓘(ℝ) 2 V → IntegrableOn V B (k.productVolume l) →
        (∀ p ∈ B, 0 ≤ V p) → (∀ p ∈ B, 0 ≤ k.productHessianTrace hl V p) →
        (k.productVolume l).real B * V (y,0) ≤
          (4:ℝ) ^ (A * (1+Real.sqrt H)) * ∫ p in B, V p ∂k.productVolume l := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  obtain ⟨A,ha,mean⟩ := ls inferInstance inferInstance hn
  refine ⟨A,ha,?_⟩
  intro k sm l H hl hH lower y B V reg int pos lap
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle P ∞ (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
    sm.productMetricRegular hl
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun p : X × ℝ => TangentSpace P p) :=
    k.metricRegular_two.product hl
  let b : ℝ := 6
  have hb : 0 < b := by norm_num [b]
  let _ : Fact (-b < b) := ⟨neg_lt_self hb⟩
  let _ : ConnectedSpace (Icc (-b) b) := Subtype.connectedSpace (isConnected_Icc (neg_lt_self hb).le)
  let T := X × Icc (-b) b
  let := Cylinder.tangentMetric J (M := X) (u := -b) (v := b)
  let incl := Cylinder.inclusion (M := X) (u := -b) (v := b)
  let z := cylinderCenter y hb
  let U := {q | riemannianEDist C z q < 1}
  have image : incl '' U = B :=
    (Cylinder.image_ball J z 1).trans (k.slabBall_one k.linked hl y (by norm_num [b]))
  have emb : MeasurableEmbedding incl := Cylinder.measurableEmbedding
  refine mean_bound_of_comap emb image int fun int' => ?_
  have margin := (k.cylinder_clearance k.linked hl y hb 5).mpr (by norm_num [b])
  have d := Cylinder.mfderiv_inclusion_bijective J (M := X) (u := -b) (v := b)
  rw [← cylinder_dimension_sub_one ι] at lower
  have ric := Domain.ricciLower C P incl d (show ManifoldRicciLower P _ from lower)
  have null : ((k.productVolume l).comap incl) ((C).boundary T) = 0 :=
    Cylinder.boundary_null J (u := -b) (v := b) _
  have vol := (k.productVolume_isProductVolume hl).cylinder (-b) b
  have test (q) (hq : q ∈ U) : 0 ≤ k.cylinderLaplacian hl (V ∘ incl) q := by
    have interior := (Cylinder.not_boundary_iff J q).mp (fun edge =>
      (margin q edge).not_gt (lt_of_lt_of_le hq (by norm_num : (1:ℝ≥0∞) ≤ 5)))
    have eq := k.cylinderLaplacian_eq hl q interior.2 (reg (incl q))
    have tr := Domain.hessianTrace_eq C P incl d V q
    exact (lap _ (image ▸ Set.mem_image_of_mem incl hq)).trans_eq (eq.trans tr).symm
  have smV := reg.comp ((Cylinder.contMDiff_inclusion J (M := X) (u := -b) (v := b)).of_le
    (by simp))
  have estimate := mean k l H hl hH (-b) b (neg_lt_self hb)
    inferInstance inferInstance (Cylinder.boundary_nonempty J) (Cylinder.smooth J) ric _ vol null
  have mass := vol.ball_mass (y := y) image null
  have sup := estimate z margin mass (V ∘ incl) smV int'
    (fun q hq => pos _ (image ▸ Set.mem_image_of_mem incl hq)) test
  have bd := (isCompact_range smV.continuous).bddAbove
  have h := mean_bound_of_sup mass (bd.mono (image_subset_range _ _)) (x := z)
    (by simp [riemannianEDist_self]; norm_num) sup
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv] at h
  exact h

end Kahler.ComplexCover
