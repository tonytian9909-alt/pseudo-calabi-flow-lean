module

public import Kahler.Polydisc
public import Kahler.PolydiscDiameter
public import Kahler.ExtremalPeak
public import Kahler.CoverVolume
public import Kahler.CoverSegment
import Mathlib.Tactic.Positivity

/-! # A local L² extension at the pole of a dyadic weight

PointL2 isolates the bound used for plurisubharmonic weights on domains
of bounded Euclidean diameter. ChartPointExtension supplies it from
hyperplane extension. The chart lifts, their fourth powers and the choice
of a single cost for every dyadic scale are proved here.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Metric ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]

def holomorphicClass (a : ComplexCover ι κ X) (i : κ) (Ω : Set (ι → ℂ)) : Set (X → ℂ) :=
  {f | ∃ g : (ι → ℂ) → ℂ, (∀ y ∈ Ω, ContDiffAt ℂ 2 g y) ∧ f = g ∘ (a.e i).symm}

theorem holomorphicClass_fourth (a : ComplexCover ι κ X) (i : κ) (Ω : Set (ι → ℂ)) :
    ∀ f ∈ a.holomorphicClass i Ω, (fun x => f x ^ 4) ∈ a.holomorphicClass i Ω := by
  rintro f ⟨g, hg, rfl⟩
  exact ⟨fun y => g y ^ 4, fun y hy => (hg y hy).pow 4, rfl⟩

variable [DecidableEq ι]

open scoped NNReal

/-- Point extension with value one, for a fixed Euclidean diameter bound.
The constant precedes the domain, weight, and pole (Demailly, §12). -/
def PointL2 (ν : Measure (ι → ℂ)) : Prop :=
  ν.IsAddHaarMeasure → 0 < Fintype.card ι → ∀ D : ℝ, 0 < D → ∃ H : ℝ, 0 < H ∧
    ∀ U : Set (ι → ℂ), WeaklyPseudoconvex U →
      (∀ x ∈ U, ∀ y ∈ U,
        dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ D) →
      ∀ Φ : (ι → ℂ) → ℝ, ContDiffOn ℝ 2 Φ U →
      (∀ y ∈ U, (gram ComplexCoordinates.X ComplexCoordinates.Y (complexify Φ) y).PosSemidef) →
      ∀ q ∈ U, ∃ g : (ι → ℂ) → ℂ, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧
        g q = 1 ∧
        let F y := ‖g y‖ ^ 2 * Real.exp (-Φ y)
        IntegrableOn F U ν ∧ (∫ y in U, F y ∂ν) ≤ H * Real.exp (-Φ q)

/-- Only the cost of the extension changes when changing the volume units. -/
theorem PointL2.smul {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] (ext : PointL2 ν)
    {c : ℝ≥0} (hc : 0 < c) : PointL2 (c • ν) := by
  intro _ hn D hd
  obtain ⟨H,hH,test⟩ := ext inferInstance hn D hd
  have hp := NNReal.coe_pos.mpr hc
  refine ⟨c * H,mul_pos hp hH,?_⟩
  intro U dom diam Φ reg psh q hq
  obtain ⟨g,dg,val,int,le⟩ := test U dom diam Φ reg psh q hq
  refine ⟨g,dg,val,?_,?_⟩
  · rw [IntegrableOn,Measure.restrict_smul]
    exact int.smul_measure_nnreal
  rw [Measure.restrict_smul,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left le hp.le

theorem PointL2.changeHaar {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] (ext : PointL2 ν)
    (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure] : PointL2 μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  exact ext.smul (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)

variable [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

omit [DecidableEq ι] in
/-- On the chart source the partial homeomorphism is a measurable
embedding. This avoids assumptions on the integrand outside the chart. -/
theorem integral_chart_transfer {ν : Measure (ι → ℂ)} {i : κ} {Ω : Set (ι → ℂ)}
    (hΩ : MeasurableSet Ω) (hs : Ω ⊆ (a.e i).source) {f : (ι → ℂ) → ℝ} {g : X → ℝ}
    (eq : ∀ y ∈ Ω, g (a.e i y) = f y) :
    (Integrable g ((ν.restrict Ω).map (a.e i)) ↔ IntegrableOn f Ω ν) ∧
      (∫ x, g x ∂(ν.restrict Ω).map (a.e i)) = ∫ y in Ω, f y ∂ν := by
  let μ := ν.restrict Ω
  let inc : (a.e i).source → (ι → ℂ) := Subtype.val
  have emb : MeasurableEmbedding inc := MeasurableEmbedding.subtypeVal (a.e i).open_source.measurableSet
  have emb' : MeasurableEmbedding (a.e i ∘ inc) :=
    (a.e i).isOpenEmbedding_restrict.measurableEmbedding
  have support : (μ.comap inc).map inc = μ := by
    rw [map_comap_subtypeVal (a.e i).open_source.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem hΩ).mono fun _ hy => hs hy)
  have meas : AEMeasurable (a.e i) ((μ.comap inc).map inc) := by
    rw [support]
    exact ((a.e i).continuousOn.mono hs).aemeasurable hΩ
  have map := meas.map_map_of_aemeasurable emb.measurable.aemeasurable
  rw [support] at map
  have pull : g ∘ a.e i =ᵐ[μ] f := (ae_restrict_mem hΩ).mono eq
  have int := emb.integrable_map_iff (μ := μ.comap inc) (g := g ∘ a.e i)
  rw [support] at int
  rw [map, emb'.integrable_map_iff, emb'.integral_map]
  refine ⟨int.symm.trans (integrable_congr pull), ?_⟩
  have h := emb.integral_map (μ := μ.comap inc) (g ∘ a.e i)
  rw [support] at h
  exact h.symm.trans (integral_congr_ae pull)

theorem PointL2.apply {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] (ext : PointL2 ν)
    (hn : 0 < Fintype.card ι) : ∃ H : ℝ, 0 < H ∧
    ∀ (k : a.Potential) (i : κ) (z : ι → ℂ) (R : ℝ), 0 < R → R ≤ 1 →
      closedBall z R ⊆ (a.e i).source → ∀ q ∈ (a.e i) '' ball z R, ∀ s : ℝ, 0 < s →
      PointExtension ((ν.restrict (ball z R)).map (a.e i))
        (fun x => s * k.v i ((a.e i).symm x)) q (a.holomorphicClass i (ball z R)) H := by
  have dim : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨H, pos, test⟩ := ext inferInstance hn (2 * Real.sqrt (Fintype.card ι)) (by positivity)
  refine ⟨H, pos, ?_⟩
  rintro k i z R hr hR closed _ ⟨q, hq, rfl⟩ s hs j
  have sub := ball_subset_closedBall.trans closed
  let c := (2 : ℝ) ^ j * s
  have hc : 0 < c := by unfold c; positivity
  let Φ (y : ι → ℂ) := c * k.v i y
  have reg : ContDiffOn ℝ 2 Φ (ball z R) :=
    contDiffOn_const.mul (((k.smooth i).mono sub).of_le (by norm_num))
  have psh (y) (hy : y ∈ ball z R) :
      (gram ComplexCoordinates.X ComplexCoordinates.Y (complexify Φ) y).PosSemidef := by
    have d := (k.smooth_at (sub hy)).of_le (show 2 ≤ 4 by norm_num)
    have eq := gram_real_linear ComplexCoordinates.X ComplexCoordinates.Y c 0
      (v := k.v i) (w := k.v i) d d
    simp only [zero_mul, add_zero, zero_smul] at eq
    unfold Φ
    rw [eq]
    exact (k.positive _ _ (sub hy)).posSemidef.smul hc.le
  obtain ⟨g, smooth, value, int, cap⟩ := test _ (weaklyPseudoconvex_ball z hr)
    (fun _ hx _ hy => polydisc_diameter hR hx hy) Φ reg psh q hq
  have center := (a.e i).left_inv (sub hq)
  refine ⟨g ∘ (a.e i).symm, ⟨g, smooth, rfl⟩, by rw [Function.comp_apply, center, value], ?_⟩
  let F (x : X) := ‖g ((a.e i).symm x)‖ ^ 2 *
    Real.exp (-(2 ^ j * (s * k.v i ((a.e i).symm x) - s * k.v i ((a.e i).symm (a.e i q)))))
  have pull (y) (hy : y ∈ ball z R) : F (a.e i y) = ‖g y‖ ^ 2 * Real.exp (-(Φ y - Φ q)) := by
    unfold F Φ c
    rw [(a.e i).left_inv (sub hy), center, mul_sub, ← mul_assoc, ← mul_assoc]
  obtain ⟨integrable, eq⟩ := integral_chart_transfer (a := a) (i := i) (ν := ν)
    measurableSet_ball sub pull
  have shift : (fun y => ‖g y‖ ^ 2 * Real.exp (-(Φ y - Φ q))) =
      (fun y => (‖g y‖ ^ 2 * Real.exp (-Φ y)) * Real.exp (Φ q)) := by
    funext y
    rw [neg_sub,sub_eq_neg_add,Real.exp_add,mul_assoc]
  rw [shift] at integrable eq
  refine ⟨integrable.mpr (int.mul_const _), eq.trans_le ?_⟩
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

end Kahler.ComplexCover
