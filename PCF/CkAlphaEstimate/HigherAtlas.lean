module

public import PCF.CkAlphaEstimate.TranslatedWindows
public import PCF.CkAlphaEstimate.HigherCover

/-! # From a geometric cover family to the higher-order estimate

The chart and norm conventions are static. Both local equations and the
pressure bound are supplied by the geometry of the existing cover family.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial ContinuationEstimates Set Metric MeasureTheory
open scoped ComplexOrder

variable {H M κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}

/-- Static chart assumptions for a cover with outer radius two and
inner radius one. The frame comparison concerns tensors at individual
points. It does not require continuously varying eigenvectors. -/
structure ChartGeometry (c : CoverFamily a H) (N : Norms H n) (e : H → ℝ) where
  charts : ∀ i, closedBall 0 2 ⊆ (a.e i).source
  c2 : ∀ A, ∃ K, ∀ h, N.potential N.α h ≤ A →
    ∀ i, Bound N.α (ball 0 2) K 2 ((c.u h).v i)
  trace : ∀ A, ∃ S, ∀ h, N.potential N.α h ≤ A → ∀ x, ∑ i, (c.frame h x).a i ≤ S
  compare : ∀ h C, (∀ x i, (c.frame h x).a i ≤ C ∧ ((c.frame h x).a i)⁻¹ ≤ C) → e h ≤ C
  range : ∀ D, ∃ R : Range n, ∀ h, e h ≤ D → ∀ i, ∀ y ∈ ball 0 2,
    ((c.u h).metric i y - R.lo).PosSemidef ∧ (R.hi - (c.u h).metric i y).PosSemidef

/-- Allow a different output norm if it can be read from the local estimates. -/
structure ChartNorms (c : CoverFamily a H) (N : Norms H n)
    (size : ℕ → H → ℝ) (e : H → ℝ) extends ChartGeometry c N e where
  read : ∀ k C, ∃ K, ∀ h,
    (∀ i, Bound N.α (ball 0 1) C (k+2) ((c.u h).v i)) → size k h ≤ K

namespace ChartNorms

variable {c : CoverFamily a H} {N : Norms H n} {size : ℕ → H → ℝ} {e : H → ℝ}
  (h : ChartNorms c N size e)
  {P : H → M → ℝ} (dP : ∀ h i, ContDiffOn ℝ 1 (P h ∘ a.e i) (a.e i).source)
  (m : ℝ)

def spectrum : Spectrum (c.equation P (c.solves dP m)) N e where
  lam z x := (c.frame z x).a
  positive z x := (c.frame z x).pos
  product z x := by
    let p := c.frame z x
    change (∏ i, p.a i) = Real.exp (c.F z x)
    rw [← c.density]
    exact p.density_prod.symm.trans p.density_exp
  trace := h.trace
  compare := h.compare

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (o : M) (w : a.Partition) (ν : Measure (Point n)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (c.b.energyFamily w ν))
  (hs : UniformMovingSobolev n (c.b.energyFamily w ν))

def patches : Patches κ (c.equation P (c.solves dP m)) N size e where
  u z := (c.u z).v
  p z := adjusted c.b (P z) o
  m := m
  c2 := h.c2
  pressure B _ := by
    obtain ⟨D, bound⟩ := adjusted_bound o w ν hp hs h.charts m B
    refine ⟨D, ?_⟩
    intro φ I sol t ht hf _
    obtain ⟨v⟩ := sol.2 t ht
    exact bound _ t v hf
  frame D := by
    obtain ⟨R, rg⟩ := h.range D
    refine ⟨R, fun z hz i => ?_⟩
    have sub : ball 0 2 ⊆ (a.e i).source := ball_subset_closedBall.trans (h.charts i)
    exact ⟨fun y hy => (((c.u z).smooth i).contDiffAt
      ((a.e i).open_source.mem_nhds (sub hy))).of_le (by norm_num),
      fun y hy => (c.u z).positive i y (sub hy),
      fun y hy => (rg z hz i y hy).1, fun y hy => (rg z hz i y hy).2⟩
  flow φ _ sol _ _ sub i := of_coverPath (f := c.path dP φ) o isOpen_interior sol.1 sol.2
    sub (ball_subset_closedBall.trans (h.charts i))
  read := h.read

include h hp hs o in
theorem higher (ell : Elliptic n N.α) (par : Parabolic n N.α) :
    ContinuationEstimates.Higher (c.equation P (c.solves dP m)) N size e :=
  (h.patches dP m o w ν hp hs).higher (h.spectrum dP m) ell par

end ChartNorms
end PCF.ParabolicTheory.Higher
