module

public import PCF.Stability.StabilityOrbit
public import PCF.Stability.StabilityLimit
public import PCF.Stability.StabilityVariation

/-! # A spectral criterion for stability modulo automorphisms

Chen–Zheng, §§7–8.

Fixed-time restart and the compactness argument for proximity to the
critical orbit are independent of the velocity evolution. Smallness of
the error in (8.1) follows by compact separation, after the spectral
gap is chosen and before any particular trajectory is selected.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set

variable {G H : Type*} [Group G] [MulAction G H] [TopologicalSpace H]
  {E size defect : H → ℝ} {K : Set H} {r R τ : ℝ}

/-- The topology on the compact regularized set must control the
indicated observables. `size` measures distance to one fixed reference
in C²ᵅ, not just a volume ratio. `defect` controls the two error terms
in (8.1). The energy is shifted to vanish at a cscK minimizer. -/
structure Basin (G : Type*) [Group G] [MulAction G H]
    (E size defect : H → ℝ) (K : Set H) : Prop where
  compact : IsCompact K
  continuity : ContinuousOn E K
  initial : ∀ d : ℝ, 0 < d → ∃ ε : ℝ, 0 < ε ∧ ∀ x, size x ≤ ε → E x ≤ d
  action : ∀ g : G, Continuous (fun x => size (g • x))
  invariant : ∀ g : G, ∀ x, E (g • x) = E x
  rigid : ∀ x ∈ K, E x ≤ 0 → ∃ g : G, size (g • x) = 0
  error : ContinuousOn defect K
  zero : ∀ x ∈ K, E x ≤ 0 → defect x = 0

/-- Low energy makes the error uniformly small on a fixed compact set.
No convergence to a critical point is invoked at this stage. -/
theorem Basin.error_small (b : Basin G E size defect K) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, E x ≤ d → defect x ≤ c := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp b.compact
  let U : Set K := {x | defect x.val < c}
  have op : IsOpen U := isOpen_lt (continuousOn_iff_continuous_domRestrict.mp b.error)
    continuous_const
  obtain ⟨d, hd, h⟩ := low_energy (isCompact_univ (X := K))
    (continuousOn_iff_continuous_domRestrict.mp b.continuity).continuousOn op
    (fun x _ he => (b.zero _ x.property he).trans_lt hc)
  exact ⟨d, hd, fun x hx he => le_of_lt (h ⟨x, hx⟩ (mem_univ _) he)⟩

/-- Uniform initial radius after fixing both the restart radius and the
error budget. The resulting bound uses a single gauge at each time for
smallness, compactness, and the defect. -/
theorem Basin.stable (b : Basin G E size defect K) (hr : 0 < r)
    (ht : 0 < τ) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ : ℝ → H, ∀ I : Set ℝ, 0 ∈ I →
      size (φ 0) ≤ ε → AntitoneOn (E ∘ φ) I →
      Restart G size E K r R τ φ I →
      Ici 0 ⊆ I ∧ ∀ t, 0 ≤ t → ∃ g : G, size (g • φ t) < R ∧
        (τ ≤ t → g • φ t ∈ K ∧ defect (g • φ t) ≤ c) := by
  obtain ⟨d, hd, sep⟩ := recenter b.compact b.continuity b.action b.rigid hr
  obtain ⟨D, hD, err⟩ := b.error_small hc
  obtain ⟨ε, he, init⟩ := b.initial _ (lt_min hd hD)
  refine ⟨min (r/2) ε, lt_min (half_pos hr) he, ?_⟩
  intro φ I start small dec step
  obtain ⟨h, hi⟩ := le_min_iff.mp small
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (init _ hi)
  obtain ⟨global, reg⟩ := iterate ht b.invariant sep start (h.trans_lt (half_lt_self hr)) h₁ step
  refine ⟨global, fun t hx => ?_⟩
  obtain ⟨g, hg, hK⟩ := reg t hx
  refine ⟨g, hg, fun hl => ⟨hK hl, err _ (hK hl) ?_⟩⟩
  rw [b.invariant]
  exact (dec start (global hx) hx).trans h₂

omit [TopologicalSpace H] in
/-- For a trivial action this is stability at the original reference
(Theorem 7.3). Without this hypothesis the gauges in Theorem 7.8 may vary. -/
theorem unmodified {φ : ℝ → H}
    (fixed : ∀ g : G, ∀ x : H, g • x = x)
    (near : ∀ t, 0 ≤ t → ∃ g : G, size (g • φ t) < R) :
    ∀ t, 0 ≤ t → size (φ t) < R := by
  intro t ht
  obtain ⟨g, hg⟩ := near t ht
  rwa [fixed] at hg

end PCF.ParabolicTheory.Stability
