module

public import Kahler.LocalMixedGreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local Chern–Levine–Nirenberg estimate with a powered cutoff

There are no derivatives of the Monge–Ampère test in the constant.
The order-k mixed term uses the coefficient of det(G + t Θ), so the
factor in the adjacent recursion is n-k, with the binomial weight included.
-/
@[expose] public section
noncomputable section
namespace Kahler.LocalMixed
open MatrixCalculus MeasureTheory Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
local notation "n" => Fintype.card ι
local notation "M" => Matrix ι ι ℂ

/-- The signed test is the Hessian of the negative of a cutoff power.
Only an upper bound on its variation is needed. -/
theorem compare_variation {G Θ A : M} (hg : G.PosDef) (ht : Θ.PosSemidef)
    {s u L : ℝ} (hs : 0 ≤ s) (hu : u ∈ Icc (-1 : ℝ) 0) (hl : 0 ≤ L)
    {k : ℕ} (hk : k < n)
    (ha : (((((k:ℝ)+1)*s^k*L : ℝ) : ℂ) • G - A).PosSemidef) :
    -u * (variation G Θ A).coeff k ≤
      (((k:ℝ)+1) * ((n:ℝ)-k) * L) * (s^k * (pencil G Θ).coeff k) := by
  have e := fun t (_ : 0 < t) => eval_pencil G Θ t
  have le := det_trace_pencil_coeff_le hg ht e (eval_variation hg ht A) ha k
  have pos := det_pencil_coeff_nonneg hg ht e k
  have diff : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have nn : 0 ≤ ((k:ℝ)+1) * s^k * L * ((n:ℝ)-k) * (pencil G Θ).coeff k := by positivity
  refine (mul_le_mul_of_nonneg_left le (neg_nonneg.mpr hu.2)).trans ?_
  exact (mul_le_of_le_one_left nn (neg_le.mpr hu.1)).trans_eq (by ring)

/-- Include the cutoff to exactly the order of the mixed factor. -/
def moment (P v χ : W → ℝ) (k : ℕ) (x : W) : ℝ :=
  χ x ^ k * (pencil (form P x) (form v x)).coeff k

variable {P v χ : (ι → ℂ) → ℝ} {U : Set (ι → ℂ)}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {L : ℝ}
  (op : IsOpen U) (hp : ContDiffOn ℝ 3 P U) (hg : ∀ x ∈ U, (form P x).PosDef)
  (hv : ContDiffOn ℝ 3 v U) (ht : ∀ x ∈ U, (form v x).PosSemidef)
  (range : ∀ x ∈ U, v x ∈ Icc (-1 : ℝ) 0) (reg : ContDiffOn ℝ 2 χ U)
  (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (nn : ∀ x ∈ U, 0 ≤ χ x)
  (hl : 0 ≤ L)
include op hp hg hv ht range reg hc hs nn hl

/-- Apply Green symmetry at order k with the signed test -χ^(k+1). -/
theorem adjacent {k : ℕ} (hk : k < n)
    (bound : ∀ x ∈ U, (((((k:ℝ)+1)*χ x^k*L : ℝ) : ℂ) • form P x -
      form (fun z => -(χ z ^ (k+1))) x).PosSemidef)
    (prev : IntegrableOn (moment P v χ k) U ν) :
    IntegrableOn (moment P v χ (k+1)) U ν ∧
      (∫ x in U, moment P v χ (k+1) x ∂ν) ≤ ((n:ℝ)-k) * L * ∫ x in U, moment P v χ k x ∂ν := by
  let h := fun z => -(χ z ^ (k+1))
  have sub : tsupport h ⊆ tsupport χ :=
    tsupport_comp_subset (g := fun t : ℝ => -(t ^ (k+1))) (by simp) χ
  obtain ⟨il,ir,eq⟩ := green ν op hp hg hv ht (reg.pow (k+1)).neg
    (hc.of_isClosed_subset (isClosed_tsupport h) sub) (sub.trans hs) k
  let c := (k:ℝ)+1
  have pc : 0 < c := by unfold c; positivity
  have e : (fun x => h x * (variation (form P x) (form v x) (form v x)).coeff k)
      =ᵐ[ν.restrict U] fun x => -(c * moment P v χ (k+1) x) := by
    filter_upwards [ae_restrict_mem op.measurableSet] with x hx
    rw [det_trace_pencil_coeff_slope (hg x hx) (ht x hx) (fun t _ => eval_pencil _ _ t)
      (eval_variation (hg x hx) (ht x hx) (form v x)) k]
    dsimp only [c,moment,h]
    ring
  have il' := Integrable.congr il e
  have int : Integrable (moment P v χ (k+1)) (ν.restrict U) := by
    have i := il'.neg.const_mul c⁻¹
    simpa only [Pi.neg_apply,neg_neg,inv_mul_cancel_left₀ pc.ne'] using i
  refine ⟨int, (mul_le_mul_iff_right₀ pc).mp ?_⟩
  rw [integral_congr_ae e,integral_neg,integral_const_mul] at eq
  rw [neg_eq_iff_eq_neg.mp eq,← integral_neg,← mul_assoc,← mul_assoc,← integral_const_mul]
  refine integral_mono_ae (Integrable.neg ir) (Integrable.const_mul prev _) ?_
  filter_upwards [ae_restrict_mem op.measurableSet] with x hx
  rw [← neg_mul]
  exact compare_variation (hg x hx) (ht x hx) (nn x hx) (range x hx) hl hk (bound x hx)

/-- Iteration through any order, including full rank. The descending
factorial records all the binomial multiplicities. -/
theorem estimate (bound : ∀ x ∈ U, ∀ j : ℕ,
    (((((j:ℝ)*χ x^(j-1)*L) : ℝ) : ℂ) • form P x -
      form (fun z => -(χ z ^ j)) x).PosSemidef)
    (base : IntegrableOn (fun x => (form P x).det.re) U ν) {k : ℕ} (hk : k ≤ n) :
    IntegrableOn (moment P v χ k) U ν ∧
      (∫ x in U, moment P v χ k x ∂ν) ≤
        ((n).descFactorial k:ℝ) * L^k * ∫ x in U, (form P x).det.re ∂ν := by
  induction k with
  | zero =>
    have eq : moment P v χ 0 = fun x => (form P x).det.re := by
      funext x
      rw [moment,pow_zero,one_mul,coeff_zero]
    simpa only [eq,pow_zero,one_mul,Nat.descFactorial_zero,Nat.cast_one]
      using And.intro base (le_refl (∫ x in U, (form P x).det.re ∂ν))
  | succ k ih =>
    have hk' : k < n := hk
    obtain ⟨prev,le⟩ := ih hk'.le
    obtain ⟨next,step⟩ := adjacent op hp hg hv ht range reg hc hs nn hl hk'
      (fun x hx => by
        simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using bound x hx (k+1)) prev
    have diff : 0 ≤ (n:ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk'.le)
    refine ⟨next,step.trans ((mul_le_mul_of_nonneg_left le (mul_nonneg diff hl)).trans_eq ?_)⟩
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk'.le,pow_succ]
    ring

end Kahler.LocalMixed
