module

public import LCMA.SuperPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Comparison of the two error profiles

Proposition 5.27. The factor four is the sum of two probability masses
and the rescaled L¹ distance between the tests. All suprema are extended.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ}
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "J" => ContinuousMap.toLp 2 (μ) ℝ

namespace SuperTest
variable {t : ℝ}

def modulus (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass) (f : X → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ v : SuperTest ν g, ⨆ z : SuperTest ν g, ⨆ _ : v.distance z ≤ s,
    ENNReal.ofReal |v.potential f - z.potential f|

omit [CompactSpace X] [Nonempty X] in
theorem le_modulus {s : ℝ} (v z : SuperTest ν g) (h : v.distance z ≤ s) :
    ENNReal.ofReal |v.potential f - z.potential f| ≤ modulus ν g f s :=
  le_iSup_of_le v (le_iSup_of_le z (le_iSup_of_le h le_rfl))

omit [CompactSpace X] [Nonempty X] in
theorem modulus_mono : Monotone (modulus ν g f) := by
  intro r s le
  exact iSup_le fun v => iSup_le fun z => iSup_le fun h => le_modulus v z (h.trans le)

theorem pairing_bound (v z : SuperTest ν g) {y : H} {A : ℝ}
    (cap : ∀ᵐ x ∂(μ), |y x| ≤ A) :
    |testPairing b ν y v.test - testPairing b ν y z.test| ≤ v.distance z * A := by
  rw [← map_sub,testPairing_apply,← Real.norm_eq_abs,distance,← integral_mul_const]
  have hi := ((a.continuous_val v.test).sub (a.continuous_val z.test)).abs
  apply norm_integral_le_of_norm_le
    ((hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const A)
  filter_upwards [cap] with x hx
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

variable (w : a.Partition)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : SlicePoisson g E Y)

variable (hb : b.Smooth) (hg : g.val.Smooth) (reg : SmoothElliptic g)
local notation "R" => l2Resolvent w ν p

omit [CompleteSpace E] [CompleteSpace Y] in
include w p hb hg reg in
theorem norm_identity (sol : ChartSolution ν g u f) :
    (⨆ v : SuperTest ν g, ENNReal.ofReal |v.potential f|) = eLpNorm u ∞ (μ) := by
  rw [← eLpNorm_congr_ae (sol.data_ae ν),← SmoothProbability.envelope a]
  simp_rw [potential_eq hb hg sol]
  exact (probe_surjective (ν := ν) w p hb hg reg).iSup_comp
    (fun q => ENNReal.ofReal |q.avg (sol.data ν)|)

omit [CompleteSpace E] [CompleteSpace Y] in
include w p hb hg reg in
theorem oscillation_identity (sol : ChartSolution ν g u f) :
    (⨆ (v : SuperTest ν g) (z : SuperTest ν g),
      ENNReal.ofReal |v.potential f - z.potential f|) =
        SmoothProbability.essentialOscillation (sol.data ν) := by
  rw [← SmoothProbability.oscillation a]
  simp_rw [potential_eq hb hg sol]
  have onto := probe_surjective (ν := ν) w p hb hg reg
  apply le_antisymm
  · refine iSup_le fun v => iSup_le fun z => ?_
    exact le_iSup_of_le (v.probe hb hg) (le_iSup_of_le (z.probe hb hg) le_rfl)
  · refine iSup_le fun q => iSup_le fun r => ?_
    obtain ⟨v,rfl⟩ := onto q
    obtain ⟨z,rfl⟩ := onto r
    exact le_iSup_of_le v (le_iSup_of_le z le_rfl)

include w p hb hg reg in
theorem error_le_modulus (sol : ChartSolution ν g u f) (ht : 0 < t) :
    sourceError w ν g f t ≤ modulus ν g f (2*t) := by
  rw [sol.sourceError_eq w ν p,errorProfile_eq w ν p ht,essentialError,
    ← SmoothProbability.envelope a]
  apply iSup_le
  intro q
  obtain ⟨v,rfl⟩ := probe_surjective (ν := ν) w p hb hg reg q
  obtain ⟨z,hz,eq⟩ := paired_error w p ht hb hg reg sol v
  rw [← eq]
  exact le_modulus v z hz

include hb hg in
private theorem pairing_formula (sol : ChartSolution ν g u f) (ht : 0 < t)
    (v : SuperTest ν g) :
    let y := sol.data ν - R ht (sol.data ν)
    v.potential f = (v.probe hb hg).avg y - t⁻¹ * testPairing b ν y v.test := by
  intro y
  rw [potential_eq hb hg sol,avg_eq hb hg v (sol.data_centered ν),
    avg_eq hb hg v (l2Resolvent_error_mean w ν p ht _)]
  have eq := DFunLike.congr_fun
    ((l2Resolvent_error_iff w ν p ht (sol.data ν) y).mpr rfl) v.test
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.neg_apply] at eq
  exact (neg_inj.mp (by rw [neg_sub]; exact eq.symm))

include p hb hg in
theorem modulus_le_error (sol : ChartSolution ν g u f) (ht : 0 < t) :
    modulus ν g f (2*t) ≤ 4 * sourceError w ν g f t := by
  rw [sol.sourceError_eq w ν p,errorProfile_eq w ν p ht,essentialError]
  let y := sol.data ν - R ht (sol.data ν)
  by_cases top : eLpNorm ⇑y ∞ (μ) = ∞
  · rw [top,ENNReal.mul_top (by norm_num)]
    exact le_top
  let A := (eLpNorm ⇑y ∞ (μ)).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have eq : ENNReal.ofReal A = eLpNorm ⇑y ∞ (μ) := ENNReal.ofReal_toReal top
  have cap := (SmoothProbability.ae_cap y ha).mp eq.ge
  rw [← eq,← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by norm_num)]
  refine iSup_le fun v => iSup_le fun z => iSup_le fun dis => ENNReal.ofReal_le_ofReal ?_
  rw [pairing_formula w p hb hg sol ht v,pairing_formula w p hb hg sol ht z]
  change |(v.probe hb hg).avg y - t⁻¹ * testPairing b ν y v.test -
    ((z.probe hb hg).avg y - t⁻¹ * testPairing b ν y z.test)| ≤ 4 * A
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht)]
  have first := (abs_sub _ _).trans
    (add_le_add ((v.probe hb hg).abs_avg_le cap) ((z.probe hb hg).abs_avg_le cap))
  have second := mul_le_mul_of_nonneg_left ((pairing_bound v z cap).trans
    (mul_le_mul_of_nonneg_right dis ha)) (inv_pos.mpr ht).le
  refine (add_le_add first second).trans_eq ?_
  field_simp
  ring

include p hb hg reg in
theorem comparison (sol : ChartSolution ν g u f) (ht : 0 < t) :
    sourceError w ν g f t ≤ modulus ν g f (2*t) ∧
    modulus ν g f (2*t) ≤ 4 * sourceError w ν g f t :=
  ⟨error_le_modulus w p hb hg reg sol ht,modulus_le_error w p hb hg sol ht⟩

end SuperTest
end LCMA
