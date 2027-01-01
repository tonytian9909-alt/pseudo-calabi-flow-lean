module

public import PCF.Stability.EquilibriumWindows
import Kahler.CompactObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping the limit near the original metric

A uniform Sobolev interpolation on the compact family allows the speed
constant to be made small by shrinking the initial energy. Compactness
in fixed coordinates then promotes small C⁰ displacements to C²ᵅ ones.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {G H X : Type*} [Group G] [MulAction G H] {m : Model H X}
    {q : Observables H X} {err : Errors H} {φ : ℝ → H}
    {K : Set H} {τ c r R B : ℝ} {size defect : H → ℝ}

/-- Sobolev evaluation followed by interpolation against a bounded high
norm. D is the gradient energy, M the squared intermediate Sobolev norm. -/
theorem fourth_power {v M D S L : ℝ} (sobolev : v^2 ≤ S*M) (interpolation : M^2 ≤ L*D) :
    |v|^4 ≤ S^2 * L * D := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs, mul_assoc]
  calc
    _ ≤ (S*M)^2 := pow_le_pow_left₀ (sq_nonneg _) sobolev 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left interpolation (sq_nonneg _)

/-- The coefficient B controls the speed after taking the fourth root.
Choose its threshold before the solution, with A a uniform interpolation
constant on the compact gauges. -/
theorem speed_of_fourth (ht : 0 < τ) (hc : 0 < c) (hB : 0 < B)
    (sol : m.Solution φ (Ici 0)) (h : Damped (q.diss ∘ φ) τ c)
    {A : ℝ} (ha : 0 < A) (init : q.diss (φ τ) ≤ B^4/A)
    (eval : ∀ t, τ ≤ t → ∀ x, |speed m (φ t) x|^4 ≤ A * q.diss (φ t)) :
    Speed (m.potential ∘ φ) (speed m ∘ φ) τ (c/4) B := by
  refine model_speed ht sol (by positivity) hB.le ?_
  · intro t ht' x
    exact fourth_decay hB ha init ((eval t ht'.le x).trans
      (mul_le_mul_of_nonneg_left (h.bound ht'.le) ha.le))

variable [TopologicalSpace H]

/-- The compact family is independent of the smaller radius ultimately
requested. Pointwise continuity of each evaluation on it suffices. -/
theorem small_on_compact (compact : IsCompact K)
    (cont : ∀ x, ContinuousOn (fun h => m.potential h x) K)
    (hs : Continuous size) (zero : ∀ h, (∀ x, m.potential h x = 0) → size h = 0)
    {η : ℝ} (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ h ∈ K, (∀ x, |m.potential h x| ≤ d) → size h < η := by
  exact Kahler.small_on_compact_of_zero compact cont hs (fun h _ => zero h) he

/-- Smallness conditions in addition to those needed for convergence.
The interpolation constant can be obtained from `fourth_power`. -/
structure NearReference (G : Type*) [Group G] [MulAction G H] (m : Model H X)
    (q : Observables H X) (size : H → ℝ) (K : Set H) (τ : ℝ) : Prop where
  finite : FiniteControl m size τ
  dominates : ∀ h x, |m.potential h x| ≤ size h
  zero : ∀ h, (∀ x, m.potential h x = 0) → size h = 0
  continuity : ContinuousOn q.diss K
  critical : ∀ h ∈ K, m.mabuchi h ≤ 0 → q.diss h = 0
  invariant : ∀ g : G, ∀ h, q.diss (g • h) = q.diss h
  interpolation : ∃ A : ℝ, 0 < A ∧ ∀ h, ∀ g : G, g • h ∈ K →
    ∀ x, |speed m h x|^4 ≤ A * q.diss h

theorem NearReference.stays (n : NearReference G m q size K τ)
    (w : Windows G m size K r R τ) (b : Basin G m.mabuchi size defect K)
    (recovery : Recovery G m q K) (limits : Limits m q err)
    (hc : 0 < c) {η : ℝ} (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, m.Solution ψ (Ici 0) → size (ψ 0) ≤ ε →
      (∀ t, τ ≤ t → ∃ g : G, g • ψ t ∈ K) → Damped (q.diss ∘ ψ) τ c →
      (∀ t, 0 ≤ t → size (ψ t) < η) ∧
      ∃ B, Speed (m.potential ∘ ψ) (speed m ∘ ψ) τ (c/4) B := by
  have geometry := recovery.regularize 1 _ w.time
  obtain ⟨L, compact, sub, _, cont, _⟩ := limits.extract _ (regular_region w.time) geometry
  have hs : Continuous size := by simpa only [one_smul] using b.action 1
  obtain ⟨d, hd, promote⟩ := small_on_compact compact cont hs n.zero he
  let p := min 1 d / 2
  have pos : 0 < p := half_pos (lt_min one_pos hd)
  have hτ := w.time
  let B := p*(c/4)
  have hB : 0 < B := mul_pos pos (by positivity)
  obtain ⟨A, ha, eval⟩ := n.interpolation
  have b' : Basin G m.mabuchi size q.diss K :=
    ⟨b.compact, b.continuity, b.initial, b.action, b.invariant, b.rigid, n.continuity, n.critical⟩
  obtain ⟨δ, hp, small⟩ := b'.error_small (show 0 < B^4/A by positivity)
  obtain ⟨r₀, h₀, init⟩ := b.initial _ hp
  obtain ⟨r₁, h₁, control⟩ := n.finite _ (lt_min pos he)
  refine ⟨min r₀ r₁, lt_min h₀ h₁, ?_⟩
  intro ψ sol h reg kin
  have hlocal := control ψ (solution_restrict w.cauchy sol (fun _ h => h.1)) (le_min_iff.mp h).2
  have inK := reg τ le_rfl
  obtain ⟨g, hg⟩ := inK
  have hdiss : q.diss (ψ τ) ≤ B^4/A := by
    rw [← n.invariant g]
    apply small _ hg
    rw [b.invariant]
    exact (w.decrease _ none sol self_mem_Ici hτ.le hτ.le).trans (init _ (le_min_iff.mp h).1)
  have v := speed_of_fourth hτ hc hB sol kin ha hdiss (fun t ht => by
    obtain ⟨g', hg'⟩ := reg t ht
    exact eval _ g' hg')
  have hinit (x) : |m.potential (ψ τ) x| ≤ p :=
    (n.dominates _ x).trans (lt_min_iff.mp (hlocal τ ⟨hτ.le, by linarith⟩)).1.le
  have disp (t : ℝ) (ht : τ ≤ t) (x : X) : |m.potential (ψ t) x| ≤ min 1 d := by
    have bound := v.bounded hinit ht x
    rw [show B/(c/4) = p from mul_div_cancel_right₀ _ (by positivity), show p+p = min 1 d by
      exact add_halves _] at bound
    exact bound
  refine ⟨?_, B, v⟩
  intro t ht
  rcases lt_or_ge t (2*τ) with early | late
  · exact (lt_min_iff.mp (hlocal t ⟨ht, early⟩)).2
  apply promote _ (sub ?_) (fun x => (le_min_iff.mp (disp t (by linarith) x)).2)
  refine ⟨ψ, _, t-τ, t, sol, ⟨by linarith, by linarith⟩, fun u hu => ?_, fun u hu => ?_, rfl⟩
  · exact show 0 ≤ u by linarith [hu.1]
  have h' : τ ≤ u := by linarith [hu.1]
  exact ⟨reg u h', fun x => (le_min_iff.mp (disp u h' x)).1⟩

end PCF.Flow.ParabolicTheory
