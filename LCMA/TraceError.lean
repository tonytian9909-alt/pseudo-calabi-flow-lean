module

public import LCMA.SourceComparison

/-! # Bounds for the essential approximation error in Corollary 1.5

The input need not be continuous. For the trace estimate the only use of
the classical trace problem is on its own smooth right hand side. No
uniform upper bound for the unscaled trace is used.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht

local notation "S" => continuousResolvent w ν p ht

/-- E_f(t) from Definition 1.3, allowed to be infinite. -/
def essentialError (p : SlicePoisson g E Y) (ht : 0 < t) (u : H) : ℝ≥0∞ :=
  eLpNorm (⇑(u - l2Resolvent w ν p ht u)) ∞ (b.probability ν)

theorem essentialError_le {u : H} {A : ℝ}
    (h : ∀ᵐ x ∂b.probability ν, |u x - R u x| ≤ A) :
    essentialError w ν p ht u ≤ ENNReal.ofReal A := by
  have ae : ∀ᵐ x ∂b.probability ν, ‖(u - R u) x‖ ≤ A := by
    filter_upwards [Lp.coeFn_sub u (R u), h] with x hx cap
    rw [hx]
    exact cap
  simpa only [essentialError, measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable _) ae

/-- The bounded-source estimate retains the coefficient Λ from ρ ≤ Λ. -/
theorem bounded_source_error {u : H} {f : X → ℝ} (h : TestedLaplacian ν g u f)
    {Λ K : ℝ} (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K) :
    essentialError w ν p ht u ≤ ENNReal.ofReal (Λ * K * t) := by
  have maj := h.error_bound w p ht (G := ContinuousMap.const X (Λ * K))
    (size.mono fun x hx => mul_le_mul (rho x) hx (abs_nonneg _) ((Real.exp_pos _).le.trans (rho x)))
  rw [continuousResolvent_const] at maj
  rw [mul_comm (Λ * K)]
  exact essentialError_le w ν p ht maj

/-- The pointwise representative of tRₜZ is identified by uniqueness
of the classical trace equation. -/
theorem continuousResolvent_trace {z : X → ℝ} (hz : a.Twice z)
    (eq : ∀ x, t⁻¹ * z x - Real.exp (b.ratio g.val x) * g.val.laplacian z x =
      Real.exp (b.ratio g.val x) * Wedge.trace (b.frame g.val x).w) :
    let Z : C(X, ℝ) := ⟨_, a.continuous_test (twice_trace_source b g.val)⟩
    ∀ x, t * S Z x = z x := by
  intro Z x
  have reg : Approx g t (t • Z : C(X, ℝ)) z := by
    apply (Approx.shifted_iff ht).mpr
    intro y
    rw [eq]
    exact (inv_mul_cancel_left₀ ht.ne' (Z y)).symm
  have act := continuousResolvent_classical w ν p ht (t • Z) ⟨z, a.continuous_test hz⟩ hz reg
  rw [map_smul] at act
  exact DFunLike.congr_fun act x

theorem trace_source_comparison {u : H} {f : X → ℝ} (h : TestedLaplacian ν g u f)
    {K : ℝ} (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w)
    {z : X → ℝ} (hz : a.Twice z)
    (eq : ∀ x, t⁻¹ * z x - Real.exp (b.ratio g.val x) * g.val.laplacian z x =
      Real.exp (b.ratio g.val x) * Wedge.trace (b.frame g.val x).w) :
    ∀ᵐ x ∂b.probability ν, |u x - R u x| ≤ K * z x := by
  let Z : C(X, ℝ) := ⟨_, a.continuous_test (twice_trace_source b g.val)⟩
  have maj := h.error_bound w p ht (G := K • Z) (by
    filter_upwards [size] with x hx
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
    exact mul_left_comm _ _ _)
  rw [map_smul] at maj
  filter_upwards [maj] with x hx
  change |u x - R u x| ≤ t * (K * S Z x) at hx
  rw [mul_left_comm, show t * S Z x = z x from continuousResolvent_trace w ν p ht hz eq x] at hx
  exact hx

/-- The trace constants are fixed before the slice, t, u, f and K. -/
theorem UniformTrace.error {A : Type*} {d : Family A X} {s : A → b.SameClass}
    (bound : UniformTrace d s) (poisson : ∀ i, SlicePoisson (s i) E Y)
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (s i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
      ∀ u : H, ∀ f, TestedLaplacian ν (s i) u f →
      ∀ K : ℝ, 0 ≤ K → (∀ᵐ x ∂(s i).val.probability ν, |f x| ≤ K * d.trace i x) →
        essentialError w ν (poisson i) ht u ≤ ENNReal.ofReal (K * (C * t ^ η)) := by
  obtain ⟨η,C,hη,small,nn,cap⟩ := bound B hB
  refine ⟨η,C,hη,small,nn,?_⟩
  intro i hf t ht ht₁ u f h K hK size
  obtain ⟨z,hz,eq⟩ := (trace_exists_unique w ν (poisson i) ht).exists
  have cmp := trace_source_comparison w ν (poisson i) ht h (K := K)
    (by simpa only [trace] using size) hz eq
  simp_rw [density,trace] at eq
  exact essentialError_le w ν (poisson i) ht (cmp.mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_left (cap i hf t ht ht₁ z hz eq x).2 hK))

end LCMA
