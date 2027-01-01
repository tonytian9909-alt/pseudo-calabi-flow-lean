module

public import PCF.CkAlphaEstimate.JointSmoothness
import Mathlib.Tactic.Ring

/-! # High derivatives and the scalar normalization

Chen–Zheng §5.6 — high derivatives and the scalar normalization.

The spatial estimates are independent of the velocity offset. For joint
regularity, either center the scalar at a fixed point or fix the offset
by the normalized equation. The latter statement uses (5.1) with the
Cheng–Tian sign for P.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Higher.ChartNorms
open Kahler ContinuationEstimates Set MeasureTheory
open scoped ContDiff

variable {H M κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}
  {E Y : ℕ → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] [∀ j, CompleteSpace (E j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
  {c : CoverFamily a H} {N : Norms H n} {size : ℕ → H → ℝ} {e : H → ℝ}
  (h : ChartNorms c N size e)
  {P : H → M → ℝ} {dP : ∀ h i, ContDiffOn ℝ 1 (P h ∘ a.e i) (a.e i).source}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (o : M) (w : a.Partition) (ν : Measure (Point n)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (c.b.energyFamily w ν))
  (hs : UniformMovingSobolev n (c.b.energyFamily w ν))
  (ell : Elliptic n N.α) (par : Parabolic n N.α)
  {B A r L m : ℝ} {φ : ℝ → H} {I : Set ℝ}

include h hp hs ell par

/-- The spatially constant term in the velocity cancels directly.
The sign of the pressure in the realization is the Chen–Zheng sign. -/
theorem centered_spacetime (b : Realization E Y (fun z => (c.u z).v) N.α
    (CoverFamily.centeredP c.φ o) (CoverFamily.centeredP c.F o)
    (fun z x => P z o - P z x))
    (i : κ) (evaluate : ∀ j : ℕ, ContDiffOn ℝ j
      (fun z : E j × Point n => b.ev j (a.e i z.2) z.1) (univ ×ˢ (a.e i).source))
    (hl : 0 < L) (sol : c.solves dP m φ I) (sub : Ico r (r+L) ⊆ I)
    (hf : ∀ t ∈ Ico r (r+L), ∀ x, |c.F (φ t) x| ≤ B)
    (hu : ∀ t ∈ Ico r (r+L), N.potential N.α (φ t) ≤ A) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point n => c.φ (φ z.1) (a.e i z.2) - c.φ (φ z.1) o)
      (Ioo r (r+L) ×ˢ (a.e i).source) := by
  refine (h.patches dP m o w ν hp hs).spacetime (h.spectrum dP m) ell par b
    (a.e i) _ evaluate hl sol sub hf hu ?_
  intro t ht x
  have inside : Ioo r (r+L) ⊆ interior I :=
    interior_maximal (Ioo_subset_Ico_self.trans sub) isOpen_Ioo
  obtain ⟨v⟩ := sol.2 t (inside ht)
  have diff := (v.flow x).sub (v.flow o)
  change HasDerivAt (fun z => c.φ (φ z) x - c.φ (φ z) o)
    (c.F (φ t) x + P (φ t) x + v.offset - (c.F (φ t) o + P (φ t) o + v.offset)) t at diff
  unfold CoverFamily.centeredP
  convert diff using 1
  ring

include o in
/-- If the velocity has no extra spatially constant offset, the actual
potential is jointly smooth in its specified normalization. -/
theorem normalized_spacetime (b : Realization E Y (fun z => (c.u z).v) N.α
    c.φ c.F (fun z x => -P z x))
    (i : κ) (evaluate : ∀ j : ℕ, ContDiffOn ℝ j
      (fun z : E j × Point n => b.ev j (a.e i z.2) z.1) (univ ×ˢ (a.e i).source))
    (hl : 0 < L) (sol : c.solves dP m φ I) (sub : Ico r (r+L) ⊆ I)
    (hf : ∀ t ∈ Ico r (r+L), ∀ x, |c.F (φ t) x| ≤ B)
    (hu : ∀ t ∈ Ico r (r+L), N.potential N.α (φ t) ≤ A)
    (norm : ∀ t ∈ Ioo r (r+L), ∃ v : (c.path dP φ).At t m, v.offset = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point n => c.φ (φ z.1) (a.e i z.2))
      (Ioo r (r+L) ×ˢ (a.e i).source) := by
  refine (h.patches dP m o w ν hp hs).spacetime (h.spectrum dP m) ell par b
    (a.e i) _ evaluate hl sol sub hf hu ?_
  intro t ht x
  obtain ⟨v, hv⟩ := norm t ht
  have d := v.flow x
  rw [hv, add_zero] at d
  rw [sub_neg_eq_add]
  exact d

end PCF.ParabolicTheory.Higher.ChartNorms
