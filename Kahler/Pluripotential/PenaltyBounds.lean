module

public import Kahler.Pluripotential.ContactVolume
public import Kahler.CoverAlpha
public import Kahler.LinearizedPotential
public import Kahler.SmoothPotential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Barriers for the penalized Monge–Ampère equation

The lower comparison uses a continuous upper-test subsolution.
The upper comparison needs just a one-sided Hessian bound on the
obstacle. Both bounds are uniform over all solutions of the equation.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {i : κ} {y : ι → ℂ} {φ ψ f : M → ℝ}

/-- At a minimum of the gap, translation gives a genuine local upper
test without imposing differentiability on the lower function. -/
theorem UpperTest.at_min {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (psh : a.UpperTest θ φ) (hf : a.Twice f) (hy : y ∈ (a.e i).source)
    (hm : IsLocalMin (fun z => f z - φ z) (a.e i y)) :
    (θ i y + a.hessian f i y).PosSemidef := by
  let m := f (a.e i y) - φ (a.e i y)
  have d := (hf i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have p := psh i y hy (fun z => (f ∘ a.e i) z - m) (d.sub contDiffAt_const)
    (sub_sub_cancel _ _) (by
      filter_upwards [((a.e i).continuousAt hy).eventually hm] with z hz
      exact le_sub_comm.mp hz)
  rw [gram_complexify_sub_const] at p
  exact p

/-- The classical second derivative comparison in the same convention. -/
theorem Twice.hessian_compare_at_min (df : a.Twice f) (dg : a.Twice ψ)
    (hy : y ∈ (a.e i).source) (hm : IsLocalMin (fun z => f z - ψ z) (a.e i y)) :
    (a.hessian f i y - a.hessian ψ i y).PosSemidef := by
  have p : a.UpperTest (fun j z => -a.hessian ψ j z) ψ := by
    apply dg.upperTest
    intro j z hz
    rw [testForm,← hessian,neg_add_cancel]
    exact Matrix.PosSemidef.zero
  simpa only [sub_eq_add_neg,add_comm] using p.at_min df hy hm

namespace Potential

variable (b : a.Potential) {v : a.Potential} {t d C β : ℝ}

theorem log_le_ratio_of_metric_lower (ht : 0 < t) (hy : y ∈ (a.e i).source)
    (low : (v.metric i y - (t : ℂ) • b.metric i y).PosSemidef) :
    Real.log (t ^ Fintype.card ι) ≤ b.ratio v (a.e i y) := by
  rw [Real.log_le_iff_le_exp (pow_pos ht _), b.exp_ratio v hy]
  exact (le_div_iff₀ (b.density_pos _ _ hy)).mpr
    (Contact.det_lower_of_sub_posSemidef ht (b.positive _ _ hy) low)

theorem ratio_le_log_of_metric_upper (hc : 0 < C) (hy : y ∈ (a.e i).source)
    (up : ((C : ℂ) • b.metric i y - v.metric i y).PosSemidef) :
    b.ratio v (a.e i y) ≤ Real.log (C ^ Fintype.card ι) := by
  have det := Contact.det_lower_of_sub_posSemidef (d := 1)
    (B := v.metric i y) (H := (C : ℂ) • b.metric i y) zero_lt_one (v.positive _ _ hy)
    (by simpa only [Complex.ofReal_one,one_smul] using up)
  rw [one_pow,one_mul,Matrix.det_smul,← Complex.ofReal_pow,Complex.re_ofReal_mul] at det
  rw [Real.le_log_iff_exp_le (pow_pos hc _),b.exp_ratio v hy]
  exact (div_le_iff₀ (b.density_pos _ _ hy)).mpr det

/-- The coefficient of φ spends exactly t of the positive background. -/
theorem metric_lower_at_penalty_min (psh : a.UpperTest b.metric φ) (rep : b.Represents v ψ)
    (lt : t < 1) (hy : y ∈ (a.e i).source)
    (hm : IsLocalMin (fun z => ψ z - (1-t) * φ z) (a.e i y)) :
    (v.metric i y - (t : ℂ) • b.metric i y).PosSemidef := by
  have p := (psh.scale (sub_pos.mpr lt)).at_min rep.twice hy hm
  rw [hessian,rep.gram hy,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] at p
  convert p using 1
  abel

variable [CompactSpace M]

theorem penalty_lower (cφ : Continuous φ) (psh : a.UpperTest b.metric φ)
    (rep : b.Represents v ψ) (hβ : 0 < β) (eq : ∀ x, b.ratio v x = β * (ψ x - f x))
    (ht : 0 < t) (lt : t < 1) (bound : ∀ x, (1-t) * φ x ≤ f x + d) (x : M) :
    (1-t) * φ x + Real.log (t ^ Fintype.card ι) / β - d ≤ ψ x := by
  have cont : Continuous (fun z => ψ z - (1-t)*φ z) :=
    (a.continuous_test rep.twice).sub (continuous_const.mul cφ)
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ _⟩ cont.continuousOn
  have low := b.metric_lower_at_penalty_min psh rep lt (a.point_mem z)
    (by rw [point_eq]; exact hm.isLocalMin (by simp))
  have h := b.log_le_ratio_of_metric_lower ht (a.point_mem z) low
  rw [point_eq,eq,mul_comm] at h
  have e : ψ z - (1-t) * φ z ≤ ψ x - (1-t) * φ x := hm (mem_univ x)
  linarith only [e,bound z,(div_le_iff₀ hβ).mpr h]

/-- A uniform one-sided obstacle bound fixes the whole penalty cost
before choosing the solution or the penalty parameter. -/
theorem penalty_upper_of_hessian (hf : a.Twice f) (hc : 0 ≤ C)
    (upper : ∀ i y, y ∈ (a.e i).source →
      ((C : ℂ) • b.metric i y - a.hessian f i y).PosSemidef)
    (rep : b.Represents v ψ) (hβ : 0 < β) (eq : ∀ x, b.ratio v x = β * (ψ x - f x))
    (x : M) : ψ x ≤ f x + Real.log ((1+C) ^ Fintype.card ι) / β := by
  have cont : Continuous (fun z => f z - ψ z) :=
    (a.continuous_test hf).sub (a.continuous_test rep.twice)
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ _⟩ cont.continuousOn
  have hy := a.point_mem z
  have cmp := hf.hessian_compare_at_min rep.twice hy
    (by rw [point_eq]; exact hm.isLocalMin (by simp))
  have h := (upper _ _ hy).add cmp
  have up : (((1+C : ℝ) : ℂ) • b.metric (a.index z) (a.point z) -
      v.metric (a.index z) (a.point z)).PosSemidef := by
    rw [hessian,hessian,rep.gram hy] at h
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    convert h using 1
    abel
  have e := b.ratio_le_log_of_metric_upper (add_pos_of_pos_of_nonneg zero_lt_one hc) hy up
  rw [point_eq,eq,mul_comm] at e
  have inc : f z - ψ z ≤ f x - ψ x := hm (mem_univ x)
  linarith only [inc,(le_div_iff₀ hβ).mpr e]

/-- The obstacle need not itself give a positive perturbation. -/
theorem penalty_upper_twice (hf : a.Twice f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v : a.Potential} {ψ : M → ℝ} {β : ℝ},
      b.Represents v ψ → 0 < β → (∀ x, b.ratio v x = β * (ψ x - f x)) →
        ∀ x, ψ x ≤ f x + B / β := by
  obtain ⟨C,hC,bd⟩ := b.form_bounds (Form.hess f hf)
  exact ⟨Real.log ((1+C) ^ Fintype.card ι),
    Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_right hC)),
    fun {_ _ _} rep hβ eq => b.penalty_upper_of_hessian hf hC
      (fun i y hy => (bd i y hy).2) rep hβ eq⟩

theorem penalty_upper (hf : a.SmoothScalar f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v : a.Potential} {ψ : M → ℝ} {β : ℝ},
      b.Represents v ψ → 0 < β → (∀ x, b.ratio v x = β * (ψ x - f x)) →
        ∀ x, ψ x ≤ f x + B / β :=
  b.penalty_upper_twice (f := f) fun i => (hf i).of_le (by simp)

end Potential
end Kahler.ComplexCover
