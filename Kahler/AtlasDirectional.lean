module

public import Kahler.AtlasSobolev
public import Kahler.DerivativeOscillation
public import Kahler.DirectionalSobolev

/-! # From directional estimates to finite-atlas Sobolev bounds

The estimate of the zero-order term uses only centering, compactness,
connectedness and the moments of the first two derivatives.
-/
@[expose] public section
namespace Kahler.ComplexCover.Shrink
open Set MeasureTheory Morrey

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X]
  [MeasurableSpace X] [CompactSpace X] [ConnectedSpace X]
  {a : ComplexCover ι κ X} (r : a.Shrink)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {q : ℝ} {k : ℕ}

theorem jetMoment_of_directional (hk : 1 ≤ k) (hq : 1 ≤ q) (gap : 0 < exponent (ι → ℂ) q)
    (P : (X → ℝ) → Prop) (reg : ∀ φ, P φ → a.SmoothScalar φ)
    (centered : ∀ φ, P φ → Centered φ)
    (bound : ∀ i V, IsOpen V → IsCompact (closure V) → closure V ⊆ (a.e i).source →
      ∀ v : ι → ℂ, ‖v‖ ≤ 1 → ∃ L : ℝ, 0 ≤ L ∧ ∀ φ, P φ →
        coordinateSobolev ν V k q (fun z => fderiv ℝ (φ ∘ a.e i) z v) ≤ L) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ φ, P φ → (r.jetMoment ν (k+1) q φ) ^ q⁻¹ ≤ L := by
  have pos := zero_lt_one.trans_le hq
  have caps (i : κ) (D : Set (ι → ℂ)) (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :=
    positive_moments_of_directional ν (fun φ => φ ∘ a.e i) P (a.e i).open_source hd sub
      pos k (fun φ h => reg φ h i) (bound i)
  have first (i : κ) (D : Set (ι → ℂ)) (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ φ, P φ → FirstBound ν D q A (fderiv ℝ (φ ∘ a.e i)) := by
    obtain ⟨A,nn,cap⟩ := caps i D hd sub
    refine ⟨A,nn,fun φ h => ⟨?_,?_⟩⟩
    · have grad := cap φ h 0 (Nat.zero_le _)
      simp_rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] at grad
      exact grad
    · have second := cap φ h 1 hk
      simp_rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at second
      exact second
  obtain ⟨C,nn,sup⟩ := a.uniform_abs_of_derivative_moments ν hq gap P reg centered first
  let D (i : κ) := closure (r.atlas.e i).source
  choose A ha cap using fun i => caps i (D i) (r.compact_source i).1 (r.compact_source i).2
  let B (i : κ) := max (ν.real (D i) * C ^ q) (A i)
  let S := ∑ i, ∑ _j ∈ Finset.range (k+1+1), B i
  have nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun _ _ => (ha i).trans (le_max_right _ _)
  refine ⟨S ^ q⁻¹,Real.rpow_nonneg nonneg _,fun φ h => Real.rpow_le_rpow ?_ ?_ (inv_nonneg.mpr pos.le)⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  cases j with
  | zero =>
    refine le_trans ?_ (le_max_left _ _)
    have hd : IsCompact (D i) := (r.compact_source i).1
    have : IsFiniteMeasure (ν.restrict (D i)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hd.measure_lt_top⟩
    have int := smooth_moment_integrable ν (a.e i).open_source hd
      (r.compact_source i).2 pos (reg φ h i) 0
    simpa only [setIntegral_const, smul_eq_mul] using
      (setIntegral_mono_on int (integrable_const (C ^ q)) hd.measurableSet
        fun y _ => by
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          exact Real.rpow_le_rpow (abs_nonneg _) (sup φ h _) pos.le)
  | succ j =>
    exact (cap i φ h j (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj)))).trans (le_max_right _ _)

end Kahler.ComplexCover.Shrink
