module

public import PCF.LCMA.RicciGeometry
public import Kahler.DyadicGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Relative volume growth at every dyadic scale

Hold the implicit metric fixed and shrink both radii by the same
dyadic factor. The factor cancels in their ratio and can only decrease
the contribution from the lower bound on Ricci curvature.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

private theorem growth_factor (n : ℕ) (m : ℝ) {r q R : ℝ} (hr : 0 < r)
    (hq : 1 ≤ q) (hR : 0 ≤ R) :
    (R * (Real.sqrt r / q) / (Real.sqrt r / q)) ^ n *
        Real.exp (Real.sqrt (m/r) * (R * (Real.sqrt r / q))) ≤
      Real.exp (((n:ℝ) + Real.sqrt m) * R) := by
  have pq := zero_lt_one.trans_le hq
  have pr := Real.sqrt_pos.mpr hr
  rw [mul_div_cancel_right₀ _ (div_pos pr pq).ne',Real.sqrt_div' _ hr.le,
    add_mul,Real.exp_add,Real.exp_natCast_mul]
  refine mul_le_mul (pow_le_pow_left₀ hR
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)) n)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  calc
    _ = Real.sqrt m * R / q := by field_simp
    _ ≤ _ := div_le_self (mul_nonneg (Real.sqrt_nonneg _) hR) hq

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {B C : ℝ} [CompactSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι)
  (smooth : SmoothImplicit p) (hc : 0 < C)
  (lower : ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ s, 0 < s → s ≤ 1 → ∀ k : a.Potential,
    k.Represents (p h).val (fun x => -s * b.ratio k x) → k.RicciLower (C/s))
include conn hn smooth hc lower

/-- The rate and the cost of changing center depend only on the
dimension and C. All volumes here use the implicit metric. -/
theorem growth_of_ricci (ext : a.RicciBalls) (cmp : DistanceComparison d B (rescaled p)) :
    ∃ A C' : ℝ, 1 ≤ A ∧ 1 ≤ C' ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ 1 → ∀ k : a.Potential,
      k.Represents (p h).val (fun x => -r * b.ratio k x) →
      DyadicGrowth (k.probability ν) (rescaled p h r) A C' := by
  let := conn
  let n := 2 * Fintype.card ι
  let m := (2 * (Fintype.card ι : ℝ) - 1) * C
  let A := (n:ℝ) + Real.sqrt m
  have hA : 1 ≤ A := (Nat.one_le_cast.mpr (show 1 ≤ n by unfold n; omega)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hC := Real.one_le_exp (zero_le_one.trans hA)
  refine ⟨A,Real.exp A,hA,hC,?_⟩
  intro h hf r hr hi k step
  obtain ⟨_,_,_,_,est⟩ := ext conn hn
  have volume (q : X) :=
    (est k (smooth h r hr k step).metricRegular _ (div_pos hc hr)
      (lower h hf r hr hi k step).intrinsic q).1
  rw [← k.probability_eq_riemannian ν] at volume
  have metric := cmp.metric h hf
  have eq := rescaled_eq (p := p) (h := h) hr step
  have pr := Real.sqrt_pos.mpr hr
  have grow (j : ℕ) (q : X) (R : ℝ) (hR : 1 ≤ R) :
      (k.probability ν).real {x | dyadicDistance (rescaled p h r) j q x < R} ≤
        Real.exp (A * R) * dyadicVolume (k.probability ν) (rescaled p h r) j q := by
    rcases hR.eq_or_lt with rfl|lt
    · exact le_mul_of_one_le_left measureReal_nonneg
        (Real.one_le_exp (by rw [mul_one]; exact zero_le_one.trans hA))
    let z := Real.sqrt 2 ^ j
    have hz : 1 ≤ z := one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two)
    have pz := zero_lt_one.trans_le hz
    have ball (s : ℝ) : {x | dyadicDistance (rescaled p h r) j q x < s} =
        k.pathBall q (s * (Real.sqrt r / z)) := by
      rw [eq,Potential.pathBall,k.pathDistance_eq k.linked]
      ext x
      change z * (k.chartDistance q x / Real.sqrt r) < s ↔
        k.chartDistance q x < s * (Real.sqrt r / z)
      rw [← lt_div_iff₀' pz,div_lt_iff₀ pr,div_mul_eq_mul_div,mul_div_assoc]
    have rad := div_pos pr pz
    have bound := volume q _ _ rad (lt_mul_of_one_lt_left rad lt)
    rw [← mul_div_assoc _ C r] at bound
    rw [dyadicVolume,ball,ball,one_mul]
    exact bound.trans (mul_le_mul_of_nonneg_right
      (growth_factor n m hr hz (zero_le_one.trans lt.le)) measureReal_nonneg)
  constructor
  · intro j q
    have opened : IsOpen {x | dyadicDistance (rescaled p h r) j q x < 1} :=
      isOpen_lt (continuous_const.mul (cmp.continuous h hf r hr hi q)) continuous_const
    have center : dyadicDistance (rescaled p h r) j q q < 1 := by
      rw [dyadicDistance,metric.diag r hr hi,mul_zero]
      exact zero_lt_one
    exact ENNReal.toReal_pos (opened.measure_pos (k.probability ν) ⟨q,center⟩).ne'
      (measure_ne_top _ _)
  · intro j q R hR
    exact (grow j q R hR).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le hC) measureReal_nonneg)
  · intro q y
    have nonneg : 0 ≤ rescaled p h r q y := by
      rw [eq]
      exact div_nonneg (Chain.distance_nonneg k.step q y) pr.le
    have larger := grow 0 y (1 + rescaled p h r q y) (le_add_of_nonneg_right nonneg)
    rw [mul_add,mul_one,Real.exp_add] at larger
    refine (measureReal_mono ?_).trans larger
    intro x hx
    simp only [Set.mem_ofPred_eq,dyadicDistance_zero] at hx ⊢
    have tri := metric.triangle r hr hi y q x
    rw [metric.symm r hr hi y q] at tri
    linarith only [tri,hx]

end PCF.LCMA
