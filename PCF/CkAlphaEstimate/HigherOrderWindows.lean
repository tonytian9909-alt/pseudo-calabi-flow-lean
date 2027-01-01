module

public import PCF.Continuation.W1pToC2Alpha

/-! # The high-order part of Cheng–Tian Lemma 4.6, uniform in the start time -/

@[expose] public section
namespace PCF.ContinuationEstimates
open Set

variable {H X : Type*}

/-- The extra estimates used for smooth compactness. Express the size
of each derivative and two-sided metric comparison separately. -/
structure Higher (d : Equation H X) (a : Norms H d.n)
    (size : ℕ → H → ℝ) (ellipticity : H → ℝ) : Prop where
  interiorSmoothing : External.InteriorSmoothing d a size
  determinant : ∀ B A : ℝ, ∃ D : ℝ, ∀ h, (∀ x, |d.F h x| ≤ B) →
    a.potential a.α h ≤ A → ellipticity h ≤ D

variable [PseudoMetricSpace X] {d : Equation H X} {a : Norms H d.n}
variable {size : ℕ → H → ℝ} {ellipticity : H → ℝ}

/-- A fixed gradient bound yields geometry after waiting ε. All constants
are chosen before φ and s, including the comparison of the two metrics. -/
theorem Higher.bootstrap (h : Higher d a size ellipticity) (r : Analysis d a)
    (B G L ε : ℝ) (hl : 0 < L) (he : 0 < ε) :
    ∃ D : ℝ, ∀ k : ℕ, ∃ K : ℝ, ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ I →
      (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico s (s+L), a.grad a.p (φ t) ≤ G) →
      ∀ t ∈ Ico (s+ε) (s+L), size k (φ t) ≤ K ∧ ellipticity (φ t) ≤ D := by
  obtain ⟨A, hA⟩ := r.c2_of_gradient B G
  obtain ⟨D, hD⟩ := h.determinant B A
  refine ⟨D, fun k => ?_⟩
  obtain ⟨K, hK⟩ := h.interiorSmoothing B A L ε hl he k
  refine ⟨K, ?_⟩
  intro φ I sol s sub hf hg t ht
  have hc := fun x hx => hA _ (hf x hx) (hg x hx)
  have hi : t ∈ Ico s (s+L) := ⟨(le_add_of_nonneg_right he.le).trans ht.1, ht.2⟩
  exact ⟨hK φ I sol s sub hf hc t ht, hD _ (hf t hi) (hc t hi)⟩

end PCF.ContinuationEstimates
