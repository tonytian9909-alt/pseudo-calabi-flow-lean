module

public import Kahler.WeightedBochner
public import PCF.W1pEstimate.Static.PressureBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pressure test in moving normal coordinates

Here s.g₀ is the moving metric, s.g is the reference metric, and a
lists the reference eigenvalues in the moving unitary frame. Thus
R = 1 + ∑ aᵢ and the log volume ratio is s.reverseLogDensity, equal to −s.F.
The proof differentiates the coordinate inverse in |∂P|². It does
not require a curvature commutator for a parallel frame.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler
open scoped Topology ComplexConjugate ComplexOrder RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {P Z a : E → ℂ} {C K S D C₁ C₂ r : ℝ}

/-- The term kept with its sign for integration by parts. -/
def remainderAt (P : E → ℂ) :=
  2*s.normalPairing P (s.complexLap P) - s.contract P (ComplexHessian.gram s.X s.Y s.reverseLogDensity s.x)

/-- The Poisson equation and the two reference Ricci bounds give the
D used in both tests. The mean scalar curvature is denoted by m. -/
theorem poisson_bound {m : ℝ}
    (eq : s.normalLap P = m - (s.ricci s.g).trace.re)
    (hl : (s.ricci s.g + (C:ℂ) • s.g s.x).PosSemidef)
    (hu : ((C:ℂ) • s.g s.x - s.ricci s.g).PosSemidef) :
    |s.normalLap P| ≤ max |m| C * (1 + Wedge.trace s.a) := by
  rw [eq, mul_add, mul_one]
  exact (abs_sub _ _).trans (add_le_add (le_max_left _ _)
    ((s.trace_abs_le hl hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      s.referenceTrace_nonneg)))

/-- Convert the two reference estimates for the smooth approximation
to the pointwise bounds h₁ and h₂ in the shifted pressure test. -/
theorem mollifier_bounds (hC₂ : 0 ≤ C₂)
    (h₁ : Wedge.metric s.w (fun i => s.component a i s.x) (fun i => s.component a i s.x) ≤
      (C₁/r)^2)
    (hl : (ComplexHessian.gram s.X s.Y a s.x + ((C₂/r^2 : ℝ):ℂ) • s.g s.x).PosSemidef)
    (hu : (((C₂/r^2 : ℝ):ℂ) • s.g s.x - ComplexHessian.gram s.X s.Y a s.x).PosSemidef) :
    (s.normSq a s.x).re ≤ (C₁/r)^2*(1 + Wedge.trace s.a) ∧
    |s.normalLap a| ≤ C₂/r^2*(1 + Wedge.trace s.a) := by
  constructor
  · apply (s.normSq_compare a).trans
    rw [mul_comm]
    exact mul_le_mul h₁ (le_add_of_nonneg_left zero_le_one) s.referenceTrace_nonneg (sq_nonneg _)
  · rw [s.normalLap_eq]
    exact (s.trace_abs_le hl hu).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      zero_le_one) (div_nonneg hC₂ (sq_nonneg _)))

theorem Bochner.of_potentials (K : ℝ)
    (hp : ContDiffAt ℝ 3 P s.x) (hz : ContDiffAt ℝ 2 Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y)
    (hc : 0 ≤ C) (hr : (s.ricci s.g + (C:ℂ) • s.g s.x).PosSemidef) :
    Bochner K (Z s.x).re (s.normalPairing Z Z) (s.normalLap Z) (s.normSq P s.x).re
      (s.mixedEnergy P) (1 + Wedge.trace s.a) C (remainderAt s P)
      (s.normalLap (s.weightedNorm K Z P) / Real.exp (K*(Z s.x).re^2)) := by
  have cross {b H : ℝ} (h : b^2 ≤ s.normalPairing Z Z * (s.normSq P s.x).re * H) :
      (2*K*(Z s.x).re * b)^2 ≤ (4*K^2*(Z s.x).re^2*s.normalPairing Z Z *
        (s.normSq P s.x).re) * H := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by ring))
  refine ⟨s.pureEnergy P, _, _, s.pureEnergy_nonneg P, s.mixedEnergy_nonneg P,
    cross (s.pure_cross_le Z P), cross (s.mixed_cross_le Z P), ?_⟩
  rw [s.weighted_bochner K hp hz rz]
  unfold remainderAt
  linarith only [s.contract_ricci_lower P hc hr, mul_nonneg hc (s.normSq_nonneg P)]

/-- (4.183)–(4.185), using the pressure itself as Z. -/
theorem bounded_of_potentials (hp : ContDiffAt ℝ 3 P s.x)
    (rp : ∀ᶠ y in 𝓝 s.x, conj (P y) = P y)
    (hc : 0 ≤ C) (hr : (s.ricci s.g + (C:ℂ) • s.g s.x).PosSemidef)
    (hk : 0 ≤ K) (hs : |(P s.x).re| ≤ S)
    (hd : |s.normalLap P| ≤ D*(1 + Wedge.trace s.a)) :
    (2*K - 16*K^2*S^2)*(s.normSq P s.x).re^2 + 3/4*s.mixedEnergy P + remainderAt s P -
      (C + 2*K*S*D)*(1 + Wedge.trace s.a)*(s.normSq P s.x).re ≤
    s.normalLap (s.weightedNorm K P P) / Real.exp (K*(P s.x).re^2) := by
  have h := Bochner.of_potentials s K hp (hp.of_le (by norm_num)) rp hc hr
  rw [s.normalPairing_self] at h
  exact h.bounded hk (s.normSq_nonneg P) hs hd

private theorem shifted (hp : DifferentiableAt ℝ P s.x) (ha : DifferentiableAt ℝ a s.x)
    (hm : (s.normSq a s.x).re ≤ (C₁/r)^2*(1 + Wedge.trace s.a)) :
    3/4*(s.normSq P s.x).re - 3*(C₁/r)^2*(1 + Wedge.trace s.a) ≤
      s.normalPairing (P-a) (P-a) := by
  have gram := s.normalPairing_gram P a
  refine shifted_gradient (s.normSq_nonneg P) (s.normSq_nonneg a) gram ?_ hm
  rw [s.normalPairing_self]
  simp only [NormalPair.normalPairing, s.normSq_re, s.component_sub hp ha, norm_sub_sq_real,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- (4.128)–(4.130). Both smoothing costs are kept outside the
coefficient of Q². No bound on the derivatives of the curvature is used. -/
theorem near_of_potentials (hp : ContDiffAt ℝ 3 P s.x) (ha : ContDiffAt ℝ 2 a s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj ((P-a) y) = (P-a) y)
    (hc : 0 ≤ C) (hr : (s.ricci s.g + (C:ℂ) • s.g s.x).PosSemidef)
    (hk : 0 ≤ K) (hs : |((P-a) s.x).re| ≤ S) (hsmall : K*S^2 ≤ 1/16)
    (hd : |s.normalLap P| ≤ D*(1 + Wedge.trace s.a))
    (h₁ : (s.normSq a s.x).re ≤ (C₁/r)^2*(1 + Wedge.trace s.a))
    (h₂ : |s.normalLap a| ≤ C₂/r^2*(1 + Wedge.trace s.a)) :
    (3*K/2 - 16*K^2*S^2)*(s.normSq P s.x).re^2 + 3/4*s.mixedEnergy P + remainderAt s P -
      (C + 6*K*(C₁/r)^2 + 2*K*S*(D + C₂/r^2))*(1 + Wedge.trace s.a)*(s.normSq P s.x).re ≤
    s.normalLap (s.weightedNorm K (P-a) P) / Real.exp (K*((P-a) s.x).re^2) := by
  have hp₂ : ContDiffAt ℝ 2 P s.x := hp.of_le (by norm_num)
  have h := Bochner.of_potentials s K hp (hp₂.sub ha) rz hc hr
  have hg := shifted s (hp.differentiableAt (by norm_num)) (ha.differentiableAt (by norm_num)) h₁
  have hl : s.normalLap (P-a) = s.normalLap P - s.normalLap a := by
    have h' := ScalarHessian.lap_linear s.X s.Y (fun _ => 1) 1 (-1) hp₂ ha
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, ← sub_eq_add_neg] at h'
    exact h'
  have hΔ : |s.normalLap (P-a)| ≤ (D + C₂/r^2)*(1 + Wedge.trace s.a) := by
    rw [hl, add_mul]
    exact (abs_sub _ _).trans (add_le_add hd h₂)
  exact h.near hk (by rw [s.normalPairing_self]; exact s.normSq_nonneg _) (s.normSq_nonneg P)
    hs hΔ ((s.normSq_nonneg a).trans h₁) hg hsmall

end PCF.ContinuationEstimates.Static.Pressure
