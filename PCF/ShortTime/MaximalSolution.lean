module

public import PCF.Continuation.LongTime
import Mathlib.Tactic.Choose

/-! # Constructing a maximal solution from short-time Cauchy theory -/

@[expose] public section
namespace PCF.Flow

open Set Filter
open scoped Topology

variable {H X : Type*} {m : Model H X}

/-- Only finite-interval Cauchy data and locality of the model's smoothness
predicate are required. Locality of the evolution equation is proved below. -/
structure LocalInputs (m : Model H X) : Prop where
  short : ∀ a : H, ∃ T : ℝ, 0 < T ∧ ∃ φ, φ 0 = a ∧ m.Solution φ (Ico 0 T)
  overlap : ∀ φ ψ S T, m.Solution φ (Ico 0 S) → m.Solution ψ (Ico 0 T) →
    φ 0 = ψ 0 → EqOn φ ψ (Ico 0 S ∩ Ico 0 T)
  smooth_local : ∀ φ I, (∀ t ∈ I, ∃ ψ J, m.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
    m.smooth φ I

/-- Relative locality of the evolution equation including the left endpoint. -/
theorem Model.Solution.locality
    (loc : ∀ φ I, (∀ t ∈ I, ∃ ψ J, m.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
      m.smooth φ I)
    (φ : ℝ → H) (I : Set ℝ)
    (cover : ∀ t ∈ I, ∃ ψ J, m.Solution ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) :
    m.Solution φ I := by
  constructor
  · apply loc
    intro t ht
    obtain ⟨ψ, J, sol, hJ, eq⟩ := cover t ht
    exact ⟨ψ, J, sol.1, hJ, eq⟩
  · intro t ht x
    obtain ⟨ψ, J, sol, hJ, eq⟩ := cover t ht
    have hj := mem_of_mem_nhdsWithin ht hJ
    rw [eq hj]
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hJ
    exact (sol.2 t hj x).congr_of_mem
      (fun r hr => congrArg (fun h => m.potential h x) (eq hr)) hj

namespace LocalInputs

/-- Restrict a solution, including its one-sided derivative at time zero. -/
theorem restrict (a : LocalInputs m) {φ : ℝ → H} {I J : Set ℝ}
    (sol : m.Solution φ J) (sub : I ⊆ J) : m.Solution φ I :=
  ⟨a.smooth_local φ I fun _ _ =>
    ⟨φ, J, sol.1, mem_of_superset self_mem_nhdsWithin sub, fun _ _ => rfl⟩,
    fun t ht x => (sol.2 t (sub ht) x).mono sub⟩

/-- Glue compatible initial intervals, transferring (6.2) by equality on a
relative neighborhood. The endpoint of each interval is excluded. -/
theorem glue (a : LocalInputs m) {φ : ℝ → H} {I : Set ℝ} (sub : I ⊆ Ici 0)
    (cov : ∀ t ∈ I, ∃ T : ℝ, t < T ∧ ∃ ψ, m.Solution ψ (Ico 0 T) ∧ EqOn φ ψ (Ico 0 T)) :
    m.Solution φ I := by
  have hnb {t T : ℝ} (ht : t < T) : Ico 0 T ∈ 𝓝[I] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T, Iio_mem_nhds ht, fun _ h => ⟨sub h.2, h.1⟩⟩
  apply Model.Solution.locality a.smooth_local
  intro t ht
  obtain ⟨T, hT, ψ, sol, eq⟩ := cov t ht
  exact ⟨ψ, Ico 0 T, sol, hnb hT, eq⟩

/-- The half-open intervals of existence glue up to the supremum of their
right endpoints. If the endpoints are unbounded the solution is global. -/
theorem localTheory (a : LocalInputs m) : LocalTheory m := by
  classical
  constructor
  · intro initial
    let S : Set ℝ := {T | 0 < T ∧ ∃ ψ, ψ 0 = initial ∧ m.Solution ψ (Ico 0 T)}
    obtain ⟨T₀, hT₀, ψ₀, h₀, sol₀⟩ := a.short initial
    have mem₀ : T₀ ∈ S := ⟨hT₀, ψ₀, h₀, sol₀⟩
    have coherent (t : ℝ) : ∃ y : H, ∀ T : ℝ, ∀ ψ : ℝ → H, ψ 0 = initial →
        m.Solution ψ (Ico 0 T) → t ∈ Ico 0 T → y = ψ t := by
      by_cases h : ∃ T : ℝ, ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ico 0 T) ∧ t ∈ Ico 0 T
      · obtain ⟨U, φ, hi, sol, hu⟩ := h
        exact ⟨φ t, fun T ψ hj sol' ht =>
          a.overlap φ ψ U T sol sol' (hi.trans hj.symm) ⟨hu, ht⟩⟩
      · exact ⟨initial, fun T ψ hi sol ht => (h ⟨T, ψ, hi, sol, ht⟩).elim⟩
    choose φ hφ using coherent
    have hi : φ 0 = initial := (hφ 0 T₀ ψ₀ h₀ sol₀ ⟨le_rfl, hT₀⟩).trans h₀
    have build (I : Set ℝ) (sub : I ⊆ Ici 0) (cov : ∀ t ∈ I, ∃ T ∈ S, t < T) :
        m.Solution φ I := by
      apply a.glue sub
      intro t ht
      obtain ⟨T, ⟨_, ψ, hj, sol⟩, hT⟩ := cov t ht
      exact ⟨T, hT, ψ, sol, fun r hr => hφ r T ψ hj sol hr⟩
    by_cases bounded : BddAbove S
    · have pos := hT₀.trans_le (le_csSup bounded mem₀)
      refine ⟨φ, some (sSup S), hi, ⟨le_rfl, pos⟩,
        build _ (fun _ ht => ht.1) (fun _ ht => exists_lt_of_lt_csSup ⟨_, mem₀⟩ ht.2), ?_⟩
      rintro T hT ⟨U, hu, ψ, sol, eq⟩
      cases hT
      have hU : U ∈ S := ⟨pos.trans hu, ψ, (eq ⟨le_rfl, pos⟩).trans hi, sol⟩
      exact (not_lt_of_ge (le_csSup bounded hU)) hu
    · exact ⟨φ, none, hi, le_rfl, build (Ici 0) Subset.rfl
        (fun t _ => not_bddAbove_iff.mp bounded t), fun _ h => by cases h⟩
  · intro φ ψ sol sol' hi t ht
    have sub : Ico 0 (t + 1) ⊆ Ici 0 := fun _ h => h.1
    have hmem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
    exact a.overlap φ ψ _ _ (a.restrict sol sub) (a.restrict sol' sub) hi ⟨hmem, hmem⟩

end LocalInputs
end PCF.Flow
