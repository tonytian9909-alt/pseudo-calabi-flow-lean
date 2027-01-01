module

public import Kahler.WeightedAverage
public import PCF.ShortTime.ChangeGauge

/-! # Construct both scalar gauges from the reference measure

Read the pressure in C(X) and use actual Bochner integrals. A gauge
translates by c when c is added to the pressure at fixed potential.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open MeasureTheory Set Kahler.WeightedAverage
open scoped ContDiff

variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Normalization (U : Set E) (e : E) where
  value : E × E → ℝ
  shift : ∀ a ∈ U, ∀ p c, value (a,p+c • e) = value (a,p) + c
  smooth : ∀ a ∈ U, ∀ p, ContDiffAt ℝ ∞ value (a,p)

namespace Normalization
variable {U : Set E} {e : E} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
  (ev : E →L[ℝ] C(X,ℝ)) (unit : ev e = 1)
  {V : ℝ} (hv : 0 < V)

/-- The logarithm of the mass relative to V, equation (3.7). -/
def exponential (U : Set E) (unit : ev e = 1) (V : ℝ) : Normalization U e where
  value z := Real.log (mass μ (ev z.2)) - Real.log V
  shift _ _ p c := by
    rw [map_add, map_smul, unit, mass_shift, Real.log_mul (mass_pos μ _).ne'
      (Real.exp_pos _).ne', Real.log_exp, add_sub_right_comm]
  smooth _ _ _ := ((mass_smooth μ).contDiffAt.comp _
    (ev.contDiff.contDiffAt.comp _ contDiffAt_snd)).log (mass_pos μ _).ne' |>.sub contDiffAt_const

include hv in
theorem exponential_zero (a p : E) :
    (exponential μ ev U unit V).value (a,p) = 0 ↔
      (∫ x, Real.exp (ev p x) ∂μ) = V := by
  change Real.log (mass μ (ev p)) - Real.log V = 0 ↔ mass μ (ev p) = V
  rw [sub_eq_zero]
  exact ⟨Real.log_injOn_pos (mass_pos μ _) hv, congrArg Real.log⟩

variable (H : E → C(X,ℝ)) (reg : ∀ a ∈ U, ContDiffAt ℝ ∞ H a)

/-- The energy convention sets the moving average of H − P to zero.
The denominator is evaluated on the same potential. -/
def energy (unit : ev e = 1) (reg : ∀ a ∈ U, ContDiffAt ℝ ∞ H a) : Normalization U e where
  value z := moment μ (H z.1, ev z.2 - H z.1) / mass μ (H z.1)
  shift a _ p c := by
    rw [map_add, map_smul, unit, add_sub_right_comm, moment_shift, add_div,
      mul_div_cancel_right₀ _ (mass_pos μ _).ne']
  smooth a ha p := by
    have d : ContDiffAt ℝ ∞ (fun z : E × E => H z.1) (a,p) :=
      (reg a ha).comp _ contDiffAt_fst
    have dp : ContDiffAt ℝ ∞ (fun z : E × E => ev z.2) (a,p) :=
      ev.contDiff.contDiffAt.comp _ contDiffAt_snd
    exact ((moment_smooth μ).contDiffAt.comp _ (d.prodMk (dp.sub d))).div
      ((mass_smooth μ).contDiffAt.comp _ d) (mass_pos μ _).ne'

theorem energy_zero (a p : E) :
    (energy μ ev H unit reg).value (a,p) = 0 ↔
      (∫ x, Real.exp (H a x) * (ev p x - H a x) ∂μ) = 0 := by
  exact div_eq_zero_iff.trans (or_iff_left (mass_pos μ (H a)).ne')

end Normalization

/-- Only the scalar component changes. The elliptic hypotheses and
the projection modulo constants are kept fixed. -/
def Poisson.regauge (P : Poisson E Y) (N : Normalization P.U P.one) : Poisson E Y :=
  { P with gauge := N.value, shift := N.shift, smoothGauge := N.smooth }

theorem Poisson.regauge_zero (P : Poisson E Y) (N : Normalization P.U P.one)
    {a : E} (ha : a ∈ P.U) : N.value (a,(P.regauge N).pressure a) = 0 :=
  congrArg Prod.snd ((P.regauge N).equation ha)

end PCF.ParabolicTheory
