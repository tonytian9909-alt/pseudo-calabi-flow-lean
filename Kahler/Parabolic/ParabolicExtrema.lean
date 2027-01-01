module

public import Kahler.CoverResolvent
public import Kahler.LeftSlope
import Kahler.UpperClassical
import Kahler.Pluripotential.ContactDeterminant

/-! # Extrema on a closed time strip

The spatial Hessian is tested in a single chart at the extremum. Left
time slopes suffice even at the final time. No differentiability at the
initial time or time regularity of the metric is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set ComplexCoordinates
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]

theorem Potential.laplacian_nonneg_of_isLocalMin {a : ComplexCover ι κ M}
    (u : a.Potential) {g : M → ℝ} {x : M} (hg : a.Twice g) (hm : IsLocalMin g x) :
    0 ≤ u.laplacian g x := by
  have hy := a.point_mem x
  have h : IsLocalMin (g ∘ a.e (a.index x)) (a.point x) :=
    IsLocalMin.comp_continuous (by rw [a.point_eq]; exact hm) ((a.e _).continuousAt hy)
  exact Contact.trace_nonneg (u.positive _ _ hy) (gram_posSemidef_of_isLocalMin
    ((hg _).contDiffAt ((a.e _).open_source.mem_nhds hy)) h)

variable [CompactSpace M] [Nonempty M] (a : ComplexCover ι κ M) (u : ℝ → a.Potential)
  {s T : ℝ} {f dt : ℝ → M → ℝ}

theorem parabolic_minimum (hst : s ≤ T)
    (hc : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ))
    (hx : ∀ t ∈ Ioc s T, a.Twice (f t))
    (hd : ∀ t ∈ Ioc s T, ∀ x, HasDerivWithinAt (fun r => f r x) (dt t x) (Icc s T) t) :
    ∃ t ∈ Icc s T, ∃ x, (∀ r ∈ Icc s T, ∀ y, f t x ≤ f r y) ∧
      (t = s ∨ (t ∈ Ioc s T ∧ dt t x ≤ (u t).laplacian (f t) x)) := by
  obtain ⟨⟨t, x⟩, ⟨ht, _⟩, hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ((nonempty_Icc.mpr hst).prod univ_nonempty) hc
  have h (r : ℝ) (hr : r ∈ Icc s T) (y : M) : f t x ≤ f r y :=
    hm (a := (r, y)) ⟨hr, mem_univ _⟩
  refine ⟨t, ht, x, h, ?_⟩
  rcases ht.1.eq_or_lt with eq | lt
  · exact Or.inl eq.symm
  have ht' : t ∈ Ioc s T := ⟨lt, ht.2⟩
  exact Or.inr ⟨ht', (time_nonpos_of_min ht' (hd t ht' x) (fun r hr => h r hr x)).trans
    ((u t).laplacian_nonneg_of_isLocalMin (hx t ht') (Eventually.of_forall (h t ht)))⟩

theorem parabolic_maximum (hst : s ≤ T)
    (hc : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ))
    (hx : ∀ t ∈ Ioc s T, a.Twice (f t))
    (hd : ∀ t ∈ Ioc s T, ∀ x, HasDerivWithinAt (fun r => f r x) (dt t x) (Icc s T) t) :
    ∃ t ∈ Icc s T, ∃ x, (∀ r ∈ Icc s T, ∀ y, f r y ≤ f t x) ∧
      (t = s ∨ (t ∈ Ioc s T ∧ (u t).laplacian (f t) x ≤ dt t x)) := by
  obtain ⟨t, ht, x, hm, he⟩ := a.parabolic_minimum u (f := -f) (dt := -dt) hst hc.neg
    (fun t ht j => (hx t ht j).neg) (fun t ht x => (hd t ht x).neg)
  refine ⟨t, ht, x, fun r hr y => neg_le_neg_iff.mp (hm r hr y), he.imp_right ?_⟩
  rintro ⟨hi, h⟩
  have e : (u t).laplacian (fun y => -f t y) x = -(u t).laplacian (f t) x := by
    simpa only [neg_one_mul, zero_mul, add_zero] using!
      (u t).laplacian_linear (hx t hi) (hx t hi) (-1) 0 x
  exact ⟨hi, neg_le_neg_iff.mp (h.trans_eq e)⟩

end Kahler.ComplexCover
