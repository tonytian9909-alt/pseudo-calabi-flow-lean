module

public import PCF.Stability.SpectralCriterion
public import PCF.Continuation.Criterion
public import PCF.Dissipation.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Restart near equilibrium in the entropy normalization

Chen–Zheng §7 for an entropy-normalized model.

Only a local solution near one reference is required to remain in a
prescribed C²ᵅ neighborhood for two fixed steps. All later restarts are
constructed by uniqueness and invariance. No pressure or volume-ratio
criterion enters this argument.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set PCF.ParabolicTheory.Stability

variable {G H X : Type*} [Group G] [MulAction G H] {m : Model H X}
  {size defect : H → ℝ} {K : Set H} {r R τ : ℝ} {φ : ℝ → H}

/-- Monotonicity is needed only on forward intervals. A solution on a
disconnected time set need not relate different connected components. -/
def EnergyDrop (m : Model H X) : Prop :=
  ∀ ψ T, m.Solution ψ (lifetime T) → AntitoneOn (m.mabuchi ∘ ψ) (lifetime T)

theorem drop_of_dissipation {D : H → ℝ} (law : External.EnergyDissipation m D)
    (nn : ∀ h, 0 ≤ D h) : EnergyDrop m := by
  intro ψ T sol s hs t ht hst
  have sub : Icc s t ⊆ lifetime T := by
    cases T with
    | none => exact fun _ h => hs.trans h.1
    | some u => exact fun _ h => ⟨hs.1.trans h.1, h.2.trans_lt ht.2⟩
  obtain ⟨cont, deriv⟩ := law ψ _ sol s t sub
  have anti : AntitoneOn (m.mabuchi ∘ ψ) (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -D (ψ x))
      (convex_Icc s t) cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (deriv x hx).hasDerivWithinAt
    · exact fun x _ => neg_nonpos.mpr (nn _)
  exact anti (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- Analytic comparisons of high derivatives are restricted to interior
states. Real-valued norm fields away from those states are immaterial. -/
def regular (m : Model H X) : Set H :=
  {h | ∃ φ I t, m.Solution φ I ∧ t ∈ interior I ∧ φ t = h}

/-- Reduce the dissipation law to the ordinary first variation of
Mabuchi's functional. The Green test uses Δv = S̄ − S and |∂v|².
Only smooth interior times are involved. -/
theorem dissipation_of_green [TopologicalSpace X] [MeasurableSpace X]
    (D : H → ℝ) (first : H → ℝ)
    (law : PCF.Flow.Variation m m.mabuchi first)
    (green : ∀ h ∈ regular m, ∃ (μ : MeasureTheory.Measure X) (v L p : X → ℝ),
      Kahler.Green μ v L p ∧ first h = (∫ x, v x * L x ∂μ) ∧ D h = ∫ x, p x ∂μ) :
    External.EnergyDissipation m D := by
  intro ψ I sol s t sub
  obtain ⟨cont, der⟩ := law ψ I sol s t sub
  refine ⟨cont, fun r hr => ?_⟩
  have inner : r ∈ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo hr
  obtain ⟨μ, v, L, p, hg, h₁, h₂⟩ := green _ ⟨ψ, I, r, sol, inner, rfl⟩
  have d := der _ hr
  rw [h₁, green_linear hg, ← h₂] at d
  exact d

/-- Local analytic inputs at a chosen reference. `size` is the C²ᵅ
distance from that reference. Regularity is needed only after waiting τ. -/
structure Windows (G : Type*) [Group G] [MulAction G H] (m : Model H X)
    (size : H → ℝ) (K : Set H) (r R τ : ℝ) : Prop where
  radius : 0 < r
  time : 0 < τ
  cauchy : ContinuationEstimates.Cauchy m.criterionEquation
  pull : ∀ g : G, ∀ ψ T, m.Solution ψ (Ico 0 T) →
    m.Solution (fun t => g • ψ t) (Ico 0 T)
  start : ∀ h, size h < r → ∃ ψ, ψ 0 = h ∧ m.Solution ψ (Ico 0 (2*τ))
  depends : ∀ ψ, m.Solution ψ (Ico 0 (2*τ)) → size (ψ 0) < r →
    ∀ t ∈ Ico 0 (2*τ), size (ψ t) < R
  smooth : ∀ ψ, m.Solution ψ (Ico 0 (2*τ)) →
    (∀ t ∈ Ico 0 (2*τ), size (ψ t) < R) → ∀ t ∈ Ico τ (2*τ), ψ t ∈ K
  decrease : EnergyDrop m

theorem solution_restrict {I J : Set ℝ}
    (c : ContinuationEstimates.Cauchy m.criterionEquation) (sol : m.Solution φ I) (sub : J ⊆ I) :
    m.Solution φ J :=
  c.locality φ J (fun _ _ => ⟨φ, I, sol, Filter.mem_of_superset self_mem_nhdsWithin
    sub, fun _ _ => rfl⟩)

/-- Comparing two solutions on a translated overlap does not require
any control of the trajectory at its terminal time. -/
private theorem agree (c : ContinuationEstimates.Cauchy m.criterionEquation)
    {ψ : ℝ → H} {s T L : ℝ}
    (old : m.Solution φ (Ico s T)) (fresh : m.Solution ψ (Ico 0 L))
    (same : ψ 0 = φ s) :
    EqOn φ (fun t => ψ (t-s)) (Ico s T ∩ Ico s (s+L)) := by
  have tr := c.translate φ s T s old
  rw [sub_self] at tr
  have eq := c.overlap _ _ _ _ tr fresh (by simpa using same.symm)
  intro t ht
  have h₀ := sub_nonneg.mpr ht.1.1
  have hi : t-s ∈ Ico 0 (T-s) ∩ Ico 0 L :=
    ⟨⟨h₀, sub_lt_sub_right ht.1.2 _⟩, ⟨h₀, by linarith [ht.2.2]⟩⟩
  simpa only [sub_add_cancel] using eq hi

/-- A uniform restart at s forces a maximal solution to contain the
whole half-open window, with equality to the restarted trajectory. -/
theorem maximal_window (c : ContinuationEstimates.Cauchy m.criterionEquation)
    {endTime : Option ℝ} {s L : ℝ} {ψ : ℝ → H}
    (sol : m.Solution φ (lifetime endTime))
    (maximal : ∀ T, endTime = some T → ¬ExtendsPast m φ T)
    (hs : s ∈ lifetime endTime)
    (fresh : m.Solution ψ (Ico 0 L)) (same : ψ 0 = φ s) :
    Ico s (s+L) ⊆ lifetime endTime ∧ EqOn φ (fun t => ψ (t-s)) (Ico s (s+L)) := by
  cases endTime with
  | none =>
    have sub : Ico s (s+L) ⊆ Ici 0 := fun _ ht => le_trans hs ht.1
    exact ⟨sub, fun _ ht => agree c (solution_restrict c sol sub) fresh same ⟨ht, ht⟩⟩
  | some T =>
    have old := solution_restrict c sol (show Ico s T ⊆ Ico 0 T from Ico_subset_Ico_left hs.1)
    have eq := agree c old fresh same
    have le : s+L ≤ T := by
      by_contra! h
      have tr := c.translate ψ 0 L (-s) fresh
      rw [zero_sub, neg_neg, sub_neg_eq_add, add_comm L] at tr
      apply maximal T rfl
      apply c.paste hs.2 h sol tr
      intro t ht
      exact eq ⟨ht, ht.1, ht.2.trans h⟩
    have sub : Ico s (s+L) ⊆ Ico s T := Ico_subset_Ico_right le
    exact ⟨sub.trans (Ico_subset_Ico_left hs.1), fun _ ht => eq ⟨sub ht, ht⟩⟩

theorem Windows.restart (w : Windows G m size K r R τ) {endTime : Option ℝ}
    (sol : m.Solution φ (lifetime endTime))
    (maximal : ∀ T, endTime = some T → ¬ExtendsPast m φ T) :
    Restart G size m.mabuchi K r R τ φ (lifetime endTime) := by
  intro s hs g h
  obtain ⟨ψ, hψ, fresh⟩ := w.start _ h
  obtain ⟨sub, eq⟩ := maximal_window w.cauchy sol maximal hs
    (w.pull g⁻¹ _ _ fresh) (by rw [hψ, inv_smul_smul])
  have bound := w.depends ψ fresh (hψ.symm ▸ h)
  have heq (t) (ht : t ∈ Ico s (s+2*τ)) : g • φ t = ψ (t-s) := by
    rw [eq ht, smul_inv_smul]
  have time := w.time
  refine ⟨sub, w.decrease _ _ sol hs (sub ⟨by linarith, by linarith⟩)
    (by linarith), ?_, ?_⟩
  · intro t ht
    rw [heq _ ht]
    exact bound _ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  · intro t ht
    rw [heq _ ⟨by linarith [ht.1], ht.2⟩]
    exact w.smooth ψ fresh bound _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Theorems 7.3 and 7.8, with an additional small-defect conclusion
for (8.5). The local theory is not required to have a uniform lifespan
outside the initial C²ᵅ neighborhood. -/
theorem Windows.global [TopologicalSpace H] (w : Windows G m size K r R τ)
    (b : Basin G m.mabuchi size defect K) (loc : LocalTheory m)
    {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0) ∧
        (∀ ψ, ψ 0 = h → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ g : G, size (g • φ t) < R ∧
          (τ ≤ t → g • φ t ∈ K ∧ defect (g • φ t) ≤ c) := by
  obtain ⟨ε, he, step⟩ := b.stable w.radius w.time hc R
  refine ⟨ε, he, fun h hh => ?_⟩
  obtain ⟨φ, T, hi, start, sol, maximal⟩ := loc.maximal h
  obtain ⟨sub, ht⟩ := step φ _ start (hi ▸ hh) (w.decrease _ _ sol)
    (w.restart sol maximal)
  have full := solution_restrict w.cauchy sol sub
  exact ⟨φ, hi, full, fun ψ hψ hsol => loc.unique _ _ full hsol (hi.trans hψ.symm), ht⟩

/-- Theorem 7.3 for any fixed small target radius with an associated
local window. No spectrum or decay estimate is needed. -/
theorem Windows.no_fields [TopologicalSpace H] (w : Windows G m size K r R τ)
    (b : Basin G m.mabuchi size defect K) (loc : LocalTheory m)
    (fixed : ∀ g : G, ∀ x : H, g • x = x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → size (φ t) < R := by
  obtain ⟨ε, he, start⟩ := w.global b loc one_pos
  refine ⟨ε, he, fun h hh => ?_⟩
  obtain ⟨φ, hi, sol, _, near⟩ := start h hh
  refine ⟨φ, hi, sol, unmodified fixed ?_⟩
  intro t ht
  obtain ⟨g, hg, _⟩ := near t ht
  exact ⟨g, hg⟩

end PCF.Flow.ParabolicTheory
