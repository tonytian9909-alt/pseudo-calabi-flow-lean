module

public import PCF.W1pEstimate.Static.Trace
public import Kahler.Diagonal
public import Kahler.Sobolev.Sobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed and moving metrics on one slice

Cheng–Tian, Corollary 4.2. Fixed and moving metrics on one slice.

We prove the moment comparison for finite real exponents. The eigenvalue
argument also applies to the gradient of a function other than the log density.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open MeasureTheory PCF.ContinuationEstimates.Pressure Finset

/-- Entries aᵢ of the metric and squared covector components bᵢ in a
background orthonormal diagonal frame. -/
structure Frame (n : ℕ) (F T g₀ g : ℝ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  pos : ∀ i, 0 < a i
  nonneg : ∀ i, 0 ≤ b i
  volume : ∏ i, a i = Real.exp F
  trace : ∑ i, (a i)⁻¹ = T
  fixed : g₀^2 = ∑ i, b i
  moving : g^2 = ∑ i, b i / a i

namespace Frame
variable {n : ℕ} {F T g₀ g B : ℝ} (s : Frame n F T g₀ g)
include s

theorem gradient (hF : F ≤ B) :
    g₀^2 ≤ Real.exp B * T^(n-1) * g^2 := by
  have ht : 0 ≤ T := (sum_nonneg fun j _ => (inv_pos.mpr (s.pos j)).le).trans_eq s.trace
  rw [s.fixed, s.moving]
  exact (Kahler.Diagonal.gradient s.pos s.volume s.trace s.nonneg).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hF) (pow_nonneg ht _))
      (sum_nonneg fun j _ => div_nonneg (s.nonneg j) (s.pos j).le))

theorem power {q : ℝ} (hq : 0 ≤ q) (hF : F ≤ B) (ht : 0 ≤ T) (hg : 0 ≤ g)
    (hg₀ : 0 ≤ g₀) :
    g₀^q ≤ Real.exp B ^ (q/2) * (T^((↑(n-1) : ℝ)*q) + g^(2*q)) := by
  have h := s.gradient hF
  let m := max (T^(n-1)) (g^2)
  have hm : 0 ≤ m := le_trans (sq_nonneg _) (le_max_right _ _)
  have h₁ : g₀^2 ≤ Real.exp B * m^2 := by
    rw [mul_assoc] at h
    rw [sq m]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (sq_nonneg _) hm) (Real.exp_pos _).le)
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^2)^(q/2) = x^q := by
    rw [← Real.rpow_natCast_mul hx, Nat.cast_ofNat, show 2*(q/2) = q by ring]
  have h₂ := Real.rpow_le_rpow (sq_nonneg _) h₁ (show 0 ≤ q/2 by positivity)
  rw [hpow g₀ hg₀, Real.mul_rpow (Real.exp_pos _).le (sq_nonneg m), hpow m hm] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.rpow_natCast_mul ht, show g^(2*q) = (g^2)^q by
    rw [← Real.rpow_natCast_mul hg, Nat.cast_ofNat]]
  rcases le_total (T^(n-1)) (g^2) with hl | hr
  · unfold m
    rw [max_eq_right hl]
    exact le_add_of_nonneg_left (by positivity)
  · unfold m
    rw [max_eq_left hr]
    exact le_add_of_nonneg_right (by positivity)

end Frame

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ]
    {F T g₀ g : X → ℝ} {B q : ℝ}

/-- First inequality of (4.26) with q in place of 2p. The exact change of
volume is only needed on continuous functions. -/
theorem compare_moments {n : ℕ} (hq : 0 ≤ q) (hf : ∀ x, |F x| ≤ B)
    (cf : Continuous F) (ct : Continuous T) (cg : Continuous g) (cg₀ : Continuous g₀)
    (ht : ∀ x, 0 ≤ T x) (hg : ∀ x, 0 ≤ g x) (hg₀ : ∀ x, 0 ≤ g₀ x)
    (frame : ∀ x, Frame n (F x) (T x) (g₀ x) (g x))
    (vol : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂ν) = ∫ x, Real.exp (-F x)*f x ∂μ) :
    moment ν q g₀ ≤ Real.exp B * Real.exp B ^ (q/2) *
      (moment μ ((↑(n-1) : ℝ)*q) T + moment μ (2*q) g) := by
  have c₀ : Continuous (fun x => g₀ x ^ q) := (Real.continuous_rpow_const hq).comp cg₀
  have i := (cf.neg.rexp.mul c₀).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have j := integrable_pow (μ := μ) ct (by positivity : 0 ≤ (↑(n-1) : ℝ)*q)
  have k := integrable_pow (μ := μ) cg (by positivity : 0 ≤ 2*q)
  unfold moment
  rw [vol _ c₀, ← integral_add j k, ← integral_const_mul]
  refine integral_mono i ((j.add k).const_mul _) fun x => ?_
  rw [mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hf x)).1]))
    ((frame x).power hq (abs_le.mp (hf x)).2 (ht x) (hg x) (hg₀ x))
    (Real.rpow_nonneg (hg₀ x) _) (Real.exp_pos _).le


/-- A finite gradient exponent adequate for any fixed target q.
Apply the trace test at this p, then take moving order 2(p+1). -/
def traceOrder (n : ℕ) (q : ℝ) : ℝ := max 2 (max q ((↑(n-1) : ℝ)*q))

theorem traceOrder_bounds (n : ℕ) (q : ℝ) :
    1 < traceOrder n q ∧ q ≤ traceOrder n q + 1 ∧
      (↑(n-1) : ℝ)*q ≤ traceOrder n q + 1 := by
  let r := max q ((↑(n-1) : ℝ)*q)
  unfold traceOrder
  exact ⟨lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _),
    le_add_of_le_of_nonneg ((le_max_left q _).trans (le_max_right 2 r)) zero_le_one,
    le_add_of_le_of_nonneg ((le_max_right q _).trans (le_max_right 2 r)) zero_le_one⟩

theorem comparison_order (n : ℕ) (q : ℝ) :
    ∃ p : ℝ, 1 < p ∧ q ≤ p+1 ∧ (↑(n-1) : ℝ)*q ≤ p+1 :=
  ⟨traceOrder n q, traceOrder_bounds n q⟩

/-- V₀ is the reference mass, b.V an upper bound for the moving mass,
B the absolute log-density bound and Z the moving gradient moment. -/
def Trace.Parameters.sobolevCost {p : ℝ} (b : Trace.Parameters p) (V₀ B q Z : ℝ) : ℝ :=
  (V₀*B^q)^q⁻¹ +
    (Real.exp B * Real.exp B^(q/2) * ((b.V + b.traceCost*(Z+1)) + (b.V + Z)))^q⁻¹

/-- A bound for the moving gradient moment alone suffices. This separates the
algebraic metric comparison from the choice of test and the source of the bound. -/
theorem compare_of_moment [IsFiniteMeasure ν] {n : ℕ} {p Z V₀ : ℝ}
    (b : Trace.Parameters p) (hq : 0 < q) (h₁ : q ≤ p+1) (h₂ : (↑(n-1) : ℝ)*q ≤ p+1)
    (hB : 0 ≤ B) (hf : ∀ x, |F x| ≤ B)
    (cf : Continuous F) (ct : Continuous T) (cg : Continuous g) (cg₀ : Continuous g₀)
    (ht : ∀ x, 0 ≤ T x) (hg : ∀ x, 0 ≤ g x) (hg₀ : ∀ x, 0 ≤ g₀ x)
    (frame : ∀ x, Frame n (F x) (T x) (g₀ x) (g x))
    (vol : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂ν) = ∫ x, Real.exp (-F x)*f x ∂μ)
    (hv : μ.real Set.univ ≤ b.V) (hv₀ : ν.real Set.univ ≤ V₀)
    (htr : moment μ (p+1) T ≤ b.traceCost * (moment μ (2*(p+1)) g + 1))
    (hz : moment μ (2*(p+1)) g ≤ Z) :
    Kahler.sobolev ν q F g₀ ≤ b.sobolevCost V₀ B q Z := by
  have hlow := Kahler.moment_lower (μ := μ) (by positivity) h₂ ct ht
  have htg := Kahler.moment_lower (μ := μ) (by positivity : 0 ≤ 2*q)
    (by linarith : 2*q ≤ 2*(p+1)) cg hg
  refine Kahler.sobolev_le hq hB cf hf hv₀
    (Real.rpow_le_rpow (moment_nonneg _ _ hg₀) ?_ (by positivity))
  refine (compare_moments hq.le hf cf ct cg cg₀ ht hg hg₀ frame vol).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ (htg.trans (add_le_add hv hz))) (by positivity))
  exact hlow.trans (add_le_add hv (htr.trans
    (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) b.traceCost_nonneg)))

/-- Corollary 4.2 as uniform boundedness for finite q. This includes the
zeroth order term. We make no linear-growth claim for the resulting constant. -/
theorem compare_sobolev [IsFiniteMeasure ν] {n : ℕ} {p D V₀ : ℝ} {u : X → ℝ}
    (b : Trace.Parameters p) (hq : 0 < q) (h₁ : q ≤ p+1) (h₂ : (↑(n-1) : ℝ)*q ≤ p+1)
    (hB : 0 ≤ B) (hf : ∀ x, |F x| ≤ B)
    (cf : Continuous F) (ct : Continuous T) (cg : Continuous g) (cg₀ : Continuous g₀)
    (ht : ∀ x, 0 ≤ T x) (hg : ∀ x, 0 ≤ g x) (hg₀ : ∀ x, 0 ≤ g₀ x)
    (frame : ∀ x, Frame n (F x) (T x) (g₀ x) (g x))
    (vol : ∀ f : X → ℝ, Continuous f → (∫ x, f x ∂ν) = ∫ x, Real.exp (-F x)*f x ∂μ)
    (hv : μ.real Set.univ ≤ b.V) (hv₀ : ν.real Set.univ ≤ V₀)
    (hu : Continuous u) (hun : ∀ x, 0 ≤ u x)
    (lo : ∀ x, b.m * u x ≤ T x) (hi : ∀ x, T x ≤ b.M * u x)
    (test : Trace.Test p b.l b.curvature b.n (Trace.mixed μ p u T)
      (moment μ p u) (Trace.mixed μ p u (fun x => g x ^ 2)))
    (hd : 0 ≤ D) (moving : Kahler.sobolev μ (2*(p+1)) F g ≤ D) :
    let Z := D^(2*(p+1))
    Kahler.sobolev ν q F g₀ ≤ b.sobolevCost V₀ B q Z := by
  intro Z
  have hp : 0 < 2*(p+1) := by linarith [b.hp]
  have hz : moment μ (2*(p+1)) g ≤ Z :=
    (Real.rpow_inv_le_iff_of_pos (moment_nonneg _ _ hg) hd hp).mp
      ((le_add_of_nonneg_left (Real.rpow_nonneg
        (moment_nonneg μ (2*(p+1)) (fun x => abs_nonneg (F x))) _)).trans moving)
  have htr := b.from_test hv hu ct cg hun ht hg lo hi test
  exact compare_of_moment b hq h₁ h₂ hB hf cf ct cg cg₀ ht hg hg₀ frame vol hv hv₀ htr hz

end PCF.ContinuationEstimates.Static
