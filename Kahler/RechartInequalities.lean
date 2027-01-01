module

public import Kahler.RechartLength

/-! # Transport of moving functional inequalities with unchanged constants

The index types of the families can differ, as local extensions outside a
chart are not determined by the metric. Compare the actual slices in
both directions without choosing a bijection between those extensions.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

theorem MovingSlice.test_iff {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (T : ∀ μ : Measure M, MovingSlice μ → Prop)
    {μ ν : Measure M} {s : MovingSlice μ} {t : MovingSlice ν}
    (base : μ = ν) (density : s.F = t.F) (domain : s.domain = t.domain)
    (grad : s.grad = t.grad) : T μ s ↔ T ν t := by
  subst ν
  have h : s = t := by
    cases s
    cases t
    simp only [MovingSlice.mk.injEq]
    exact ⟨density,domain,grad⟩
  rw [h]

namespace ComplexCover.Rechart
variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] [Fintype κ] [Fintype J]
  {a : ComplexCover ι κ M} (r : a.Rechart J) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (w : a.Partition) (w' : r.atlas.Partition) {b u : a.Potential} {φ : M → ℝ}
  {v : r.atlas.Potential}

theorem test_iff (p : b.Represents u φ) (q : (r.pull b).Represents v φ)
    (T : ∀ μ : Measure M, MovingSlice μ → Prop) :
    T _ ((r.pull b).energyFamily w' ν q.member) ↔ T _ (b.energyFamily w ν p.member) := by
  refine MovingSlice.test_iff T (r.probability b ν) ?_ ?_ (r.length_of_represents p q)
  · exact ((q.zero_of_same (r.represents p)).ratio_eq_of_zero (r.pull b)).trans (r.ratio b u)
  · ext f
    exact ⟨r.regular_of_pull (by simp),fun hf j =>
      (hf (r.old j)).comp (((r.hol j).of_le (by simp)).restrict_scalars ℝ).contDiffOn
        fun _ hy => r.mem hy⟩

variable (b)

theorem family_iff (T : ∀ μ : Measure M, MovingSlice μ → Prop) :
    (∀ v, T _ ((r.pull b).energyFamily w' ν v)) ↔ (∀ u, T _ (b.energyFamily w ν u)) := by
  constructor
  · rintro h ⟨u,φ,p⟩
    exact (r.test_iff ν w w' p (r.represents p) T).mp (h _)
  · rintro h ⟨v,φ,q⟩
    obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨v,q⟩
    exact (r.test_iff ν w w' p q T).mpr (h _)

theorem poincare_iff :
    UniformMovingPoincare ((r.pull b).energyFamily w' ν) ↔
      UniformMovingPoincare (b.energyFamily w ν) := by
  have eq (p B C : ℝ) := r.family_iff ν w w' b
    (fun _ s => s.densityMoment p ≤ B → s.Poincare C)
  simp only [UniformMovingPoincare,eq]

theorem sobolev_iff (n : ℕ) :
    UniformMovingSobolev n ((r.pull b).energyFamily w' ν) ↔
      UniformMovingSobolev n (b.energyFamily w ν) := by
  have eq (p B χ C : ℝ) := r.family_iff ν w w' b
    (fun _ s => s.densityMoment p ≤ B → s.Sobolev χ C)
  simp only [UniformMovingSobolev,eq]

end ComplexCover.Rechart
end Kahler
