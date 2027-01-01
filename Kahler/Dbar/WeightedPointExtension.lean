module

public import Kahler.LogPole
public import Kahler.DomainDilation
public import Kahler.DilationIntegral
public import Kahler.PointExtension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear

/-! # From logarithmic point extension to a uniform chart estimate

Demailly, Corollary 12.9, with a point as the zero set of a section
of the trivial flat bundle of rank n. We use only diameter at most one.
The determinant is computed before dropping the logarithmic pole.
Dilation then contributes the full real dimension to the constant.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory LogPole
open scoped ContDiff NNReal

variable {ι : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)

/-- Section s(z) = (z-q)/exp(1), prescribed value one. The constant is
uniform in the domain, weight and pole on this fixed diameter scale. -/
def DemaillyPointAt (ι : Type*) [Fintype ι] (C : ℝ) : Prop :=
  ∀ U : Set (ι → ℂ), PSHDomain U →
    (∀ x ∈ U, ∀ y ∈ U, dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ 1) →
    ∀ Φ : (ι → ℂ) → ℝ, ContinuousPSHOn U Φ → ∀ q ∈ U,
    let c := Real.exp (-1)
    let s := sectionMap c q
    ContDiff ℂ ∞ s → (∀ z ∈ U, s z = 0 ↔ z = q) →
    (fderiv ℂ s q).det ≠ 0 → (∀ z ∈ U, radius c q z ≤ Real.exp (-1)) →
    ∃ g : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ g U ∧ g q = 1 ∧
      let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z) / divisor c q z
      IntegrableOn F U volume ∧
        (∫ z in U, F z) ≤ C / ‖(fderiv ℂ s q).det‖ ^ 2 * Real.exp (-Φ q)

/-- Corollary 12.9 for the trivial flat bundle of positive rank n. -/
def DemaillyPoint (ι : Type*) [Fintype ι] : Prop :=
  0 < Fintype.card ι → ∃ C : ℝ, 0 < C ∧ DemaillyPointAt ι C

/-- A uniform point extension bound in specified volume units, for all
domains of Euclidean diameter at most D. The weight may be continuous. -/
def PointExtensionBound (ν : Measure W) (D H : ℝ) : Prop :=
  ∀ U : Set W, PSHDomain U →
    (∀ x ∈ U, ∀ y ∈ U, dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ D) →
    ∀ Φ : W → ℝ, ContinuousPSHOn U Φ → ∀ q ∈ U,
    ∃ g : W → ℂ, AnalyticOnNhd ℂ g U ∧ g q = 1 ∧
      let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z)
      IntegrableOn F U ν ∧ (∫ z in U, F z ∂ν) ≤ H * Real.exp (-Φ q)

variable {C D H : ℝ} {ν : Measure (ι → ℂ)}

/-- Dropping the logarithmic denominator costs no factor. The inverse
squared Jacobian of the section contributes exactly exp(2n). -/
theorem DemaillyPointAt.unit (ext : DemaillyPointAt ι C) (hn : 0 < Fintype.card ι) :
    PointExtensionBound (volume : Measure W) 1 (C * Real.exp (2 * Fintype.card ι)) := by
  let c := Real.exp (-1)
  have hc : 0 < c := Real.exp_pos _
  intro U dom diam Φ psh q hq
  have small : ∀ z ∈ U, radius c q z ≤ Real.exp (-1) := fun _ hz => radius_le_one diam hq hz
  have det := det_sq hc q q
  have nz : (fderiv ℂ (sectionMap c q) q).det ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at det
    exact (pow_pos hc _).ne det
  obtain ⟨g,hol,val,int,cap⟩ :=
    ext U dom diam Φ psh q hq (smooth c q) (fun _ _ => eq_zero_iff hc) nz small
  have cont : ContinuousOn (fun z => ‖g z‖ ^ 2 * Real.exp (-Φ z)) U :=
    (hol.continuousOn.norm.pow _).mul psh.cont.neg.rexp
  obtain ⟨ok,le⟩ := integrable_le volume hn dom.isOpen hc small
    (cont.aestronglyMeasurable dom.isOpen.measurableSet) (fun _ _ => by positivity) int
  have cost : C / c ^ (2 * Fintype.card ι) = C * Real.exp (2 * Fintype.card ι) := by
    rw [← Real.exp_natCast_mul, mul_neg_one, Real.exp_neg, div_inv_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [det, cost] at cap
  exact ⟨g,hol,val,ok,le.trans cap⟩

/-- Pulling back along z ↦ z / D preserves the value at the pole.
The only change in the estimate is the real volume Jacobian. -/
theorem PointExtensionBound.dilate [ν.IsAddHaarMeasure] (ext : PointExtensionBound ν 1 H)
    (hd : 0 < D) : PointExtensionBound ν D (D ^ (2 * Fintype.card ι) * H) := by
  intro U dom diam Φ psh q hq
  let V := {y | D • y ∈ U}
  have mem (z : W) (hz : z ∈ U) : D⁻¹ • z ∈ V := by
    change D • D⁻¹ • z ∈ U
    rwa [smul_inv_smul₀ hd.ne']
  obtain ⟨g,hol,val,int,cap⟩ := ext V (dom.dilate hd) (dilate_diameter hd diam)
    _ (psh.dilate hd) _ (mem q hq)
  obtain ⟨ok,eq⟩ := integral_dilation hd dom.isOpen.measurableSet int
  have dim : Module.finrank ℝ W = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  simp only [smul_inv_smul₀ hd.ne',dim] at ok eq cap
  refine ⟨fun z => g (D⁻¹ • z), fun z hz => ?_, val, ok, ?_⟩
  · let L : W →L[ℂ] W := D⁻¹ • ContinuousLinearMap.id ℂ W
    exact (hol (L z) (mem z hz)).comp (L.analyticAt z)
  · rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left cap (pow_nonneg hd.le _)

theorem PointExtensionBound.smul (ext : PointExtensionBound ν D H) (a : ℝ≥0) :
    PointExtensionBound (a • ν) D (a * H) := by
  intro U dom diam Φ psh q hq
  obtain ⟨g,hol,val,int,cap⟩ := ext U dom diam Φ psh q hq
  refine ⟨g,hol,val,?_,?_⟩
  · rw [IntegrableOn, Measure.restrict_smul]
    exact int.smul_measure_nnreal
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left cap a.coe_nonneg

/-- The original constant C works at all diameters after the two
explicit factors for the real dilation and the complex section. -/
theorem DemaillyPointAt.scaled (ext : DemaillyPointAt ι C) (hn : 0 < Fintype.card ι)
    (hd : 0 < D) : PointExtensionBound (volume : Measure W) D
      (D ^ (2 * Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι))) :=
  (ext.unit hn).dilate hd

/-- The diameter used for every coordinate polydisc of radius at most
one. The measure factor a and the dimension fix the cost before the
choice of chart, dyadic weight or center. -/
theorem DemaillyPointAt.polydisc (ext : DemaillyPointAt ι C) (hn : 0 < Fintype.card ι)
    (a : ℝ≥0) :
    let D := 2 * Real.sqrt (Fintype.card ι)
    PointExtensionBound (a • (volume : Measure W)) D
      (a * (D ^ (2 * Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι)))) := by
  have dim : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
  exact (ext.scaled hn (mul_pos zero_lt_two (Real.sqrt_pos.mpr dim))).smul a

theorem DemaillyPoint.unit (ref : DemaillyPoint ι) (hn : 0 < Fintype.card ι) :
    ∃ H : ℝ, 0 < H ∧ PointExtensionBound (volume : Measure W) 1 H := by
  obtain ⟨C,hC,ext⟩ := ref hn
  exact ⟨_,mul_pos hC (Real.exp_pos _),ext.unit hn⟩

/-- One C for all diameters. In particular the choice precedes Φ and q. -/
theorem DemaillyPoint.scaled (ref : DemaillyPoint ι) (hn : 0 < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      ∀ U : Set W, PSHDomain U →
      (∀ x ∈ U, ∀ y ∈ U, dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ D) →
      ∀ Φ : W → ℝ, ContinuousPSHOn U Φ → ∀ q ∈ U,
      ∃ g : W → ℂ, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧ g q = 1 ∧
        let F z := ‖g z‖ ^ 2 * Real.exp (-Φ z)
        IntegrableOn F U volume ∧
          (∫ z in U, F z) ≤ D ^ (2 * Fintype.card ι) * C * Real.exp (-Φ q) := by
  obtain ⟨C,hC,ext⟩ := ref hn
  refine ⟨C * Real.exp (2 * Fintype.card ι),mul_pos hC (Real.exp_pos _),?_⟩
  intro D hd U dom diam Φ psh q hq
  obtain ⟨g,hol,val,est⟩ := ext.scaled hn hd U dom diam Φ psh q hq
  exact ⟨g,fun z hz => (hol z hz).contDiffAt,val,est⟩

/-- Converting the scale-one estimate to a family keeps the factor
`D^(2n)` outside the quantifiers over domains, weights and poles. -/
theorem PointExtensionBound.pointL2 [DecidableEq ι] {ν : Measure W} {C : ℝ}
    (ext : PointExtensionBound ν 1 C) (pos : 0 < C) : ComplexCover.PointL2 ν := by
  intro _ _ D hd
  refine ⟨_, mul_pos (pow_pos hd (2 * Fintype.card ι)) pos, ?_⟩
  intro U dom diam Φ reg levi q hq
  obtain ⟨g, hol, val, est⟩ := ext.dilate hd U dom.pshDomain diam Φ
    ((continuousPSHOn_iff_gram dom.isOpen reg).mpr levi) q hq
  exact ⟨g, fun z hz => (hol z hz).contDiffAt, val, est⟩

/-- Alternative sufficient hypothesis for users of logarithmic weights. -/
theorem DemaillyPoint.pointL2 [DecidableEq ι] (ref : DemaillyPoint ι) :
    ComplexCover.PointL2 (volume : Measure W) := by
  intro haar hn
  obtain ⟨C, pos, ext⟩ := ref.unit hn
  exact ext.pointL2 pos haar hn

end Kahler
