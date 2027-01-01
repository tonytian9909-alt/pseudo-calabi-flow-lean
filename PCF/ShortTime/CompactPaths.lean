module

public import PCF.Linearization.FiniteInterval
import Mathlib.Topology.Order.ProjIcc

/-! # A common lifespan and joint continuity for varying initial data -/
@[expose] public section
open Set Filter Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped Topology

/-- Evaluation of a continuous family of paths up to both endpoints. The
extension by zero in `read` is only used on the closed time interval. -/
theorem Kahler.Parabolic.TimePath.continuousWithinAt_read
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {T r : ℝ} {p : X → TimePath T E} {x : X}
    (hp : ContinuousAt p x) (hr : r ∈ Icc 0 T) :
    ContinuousWithinAt (fun z : X × ℝ => read (p z.1) z.2)
      (univ ×ˢ Icc (0 : ℝ) T) (x, r) := by
  have c : ContinuousAt (fun z : X × ℝ => p z.1 (projIcc 0 T (hr.1.trans hr.2) z.2))
      (x, r) :=
    (hp.comp (x := (x, r)) continuous_fst.continuousAt).eval
      (continuous_projIcc.comp continuous_snd).continuousAt
  refine c.continuousWithinAt.congr_of_mem ?_ ⟨mem_univ _, hr⟩
  intro z hz
  rw [at_mem _ hz.2, projIcc_of_mem _ hz.2]

namespace PCF.ParabolicTheory.Operator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : Operator E F}

/-- Compactness fixes a single positive lifespan before the base datum is
chosen. Each local family solves the equation for all nearby initial values
in the ambient space, with joint continuity even at the two time endpoints. -/
theorem Theory.compact_paths (th : G.Theory) {K : Set E} (hk : IsCompact K)
    (sub : K ⊆ G.U) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ∈ K, ∃ u : E → ℝ → E,
      (∀ᶠ y in 𝓝 x, G.Solution (u y) (Icc 0 T) ∧ u y 0 = y) ∧
      ∀ r ∈ Icc 0 T, ContinuousWithinAt (fun z : E × ℝ => u z.1 z.2)
        (univ ×ˢ Icc (0 : ℝ) T) (x, r) := by
  obtain ⟨T, ht, start⟩ := th.ready.uniform hk sub
  refine ⟨T, ht, fun x hx => ?_⟩
  obtain ⟨v, init, sol⟩ := start x hx
  obtain ⟨U, p, _, op, base, _, smooth, _, paths⟩ := th.smooth_on ht sol
  rw [init] at base
  have near := op.mem_nhds base
  refine ⟨fun y => read (p y), ?_, fun _ hr =>
    continuousWithinAt_read (smooth.continuousOn.continuousAt near) hr⟩
  filter_upwards [near] with y hy
  exact ⟨(paths y hy).2.1, (paths y hy).1⟩

end PCF.ParabolicTheory.Operator
