module

public import Kahler.HolderSpaces.LittleHolder

/-! # Joint continuity of little Hölder pullback

A local uniform bound on the Lipschitz constants suffices. There is no
differentiability or invertibility assumption on the maps of the base.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter
open scoped Topology NNReal

variable {X Z B A : Type*} [MetricSpace X] [MetricSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace A] {β : ℝ}

def pull (hb : 0 < β) {K : ℝ≥0} {g : Z → X} (hg : LipschitzWith K g)
    (u : Space β X B) : Space β Z B := by
  refine lift (forget u ∘ g) ((forget u).continuous.comp hg.continuous) ?_
  have hq : Continuous (quotient β (forget u)) := by
    rw [show quotient β (forget u) = increments u from funext fun z => (increments_apply u z).symm]
    exact (increments u).continuous
  have h := continuous_quotient_comp (A := Unit) (f := fun _ => forget u) (g := fun _ => g)
    hb ((forget u).continuous.comp continuous_snd) (hq.comp continuous_snd)
    (hg.continuous.comp continuous_snd) (fun _ => ⟨K, Eventually.of_forall fun _ => hg⟩)
  exact h.comp (continuous_const (y := () ) |>.prodMk continuous_id)

@[simp] theorem ev_pull (hb : 0 < β) {K : ℝ≥0} {g : Z → X} (hg : LipschitzWith K g)
    (u : Space β X B) (x : Z) : ev x (pull hb hg u) = ev (g x) u := rfl

variable [CompactSpace X] [CompactSpace Z]

theorem norm_pull_le (hb : 0 < β) {K : ℝ≥0} {g : Z → X} (hg : LipschitzWith K g)
    (u : Space β X B) :
    ‖pull hb hg u‖ ≤ max 1 ((K : ℝ)^β) * ‖u‖ := by
  have hm := le_max_left (1 : ℝ) ((K : ℝ)^β)
  have hn := mul_nonneg (zero_le_one.trans hm) (norm_nonneg u)
  rw [norm_def, max_le_iff, ContinuousMap.norm_le _ hn, ContinuousMap.norm_le _ hn]
  constructor
  · intro x
    exact (norm_ev_le u (g x)).trans (le_mul_of_one_le_left (norm_nonneg _) hm)
  · intro z
    exact (norm_quotient_comp_le hb (forget u) hg z).trans (mul_le_mul
      (le_max_right _ _) (norm_quotient_le u _) (norm_nonneg _) (zero_le_one.trans hm))

/-- A pointwise description of the family suffices, independently of the
construction of its values in the target space. -/
theorem continuous_pull (hb : 0 < β) {u : A → Space β X B} {v : A → Space β Z B}
    {g : A → Z → X} (hu : Continuous u) (hg : Continuous (fun z : A × Z => g z.1 z.2))
    (hl : ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (g b))
    (eq : ∀ a z, ev z (v a) = ev (g a z) (u a)) : Continuous v := by
  obtain ⟨hf,hq⟩ := continuous_iff.mp hu
  refine continuous_iff.mpr ⟨?_,?_⟩
  · simp_rw [eq]
    exact hf.comp (continuous_fst.prodMk hg)
  · have desc (a : A) : ⇑(forget (v a)) = forget (u a) ∘ g a := funext (eq a)
    simp_rw [desc]
    exact continuous_quotient_comp (f := fun a => forget (u a)) (g := g) hb hf hq hg hl

end Kahler.Little
