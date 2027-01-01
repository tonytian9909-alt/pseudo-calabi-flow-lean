module

public import PCF.Flow.CoverModel
public import PCF.Flow.Inputs
public import Kahler.Energy.CoverMabuchiCocycle
public import Kahler.Energy.CoverMabuchiPull
public import Kahler.CoverPotentialPull
public import Kahler.CoverSubstitution
public import Kahler.InvariantDifference
import Mathlib.Tactic.Abel

/-! # Transport of energy by a change of coordinates

The background pullback and the potential law modulo constants
transport both endpoint metrics and their full volume measures.
The orbit increment of the energy vanishes as soon as the energy is
bounded below. This applies also when no minimizing state is known.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {A : PCF.ParabolicTheory.Operator E F} {G : Type*} [Group G] [MulAction G H]
  {c : CoverModel H a ν A} {base : H}

structure Pullback (c : CoverModel H a ν A) (G : Type*) [Group G] [MulAction G H]
    (base : H) where
  pre : G → X → X
  hol : ∀ g, a.MapsHolomorphically (pre g)
  bij : ∀ g, Function.Bijective (pre g)
  zero : ∀ x, c.family.φ base x = 0
  potentialClass : ∀ g : G, ∀ h, ∃ k : ℝ, ∀ x,
    c.family.φ (g • h) x = c.family.φ (g • base) x + c.family.φ h (pre g x) - k
  background : ∀ g : G, c.family.b.MetricPull (c.family.u (g • base)) (pre g)

namespace Pullback
variable (d : c.Pullback G base)
include d

omit [Nonempty X] in
private theorem offset (g : G) (h : H) :
    ∃ k, (fun x => (c.family.φ (g • h) - c.family.φ (g • base)) x - k) =
      c.family.φ h ∘ d.pre g := by
  obtain ⟨k,hk⟩ := d.potentialClass g h
  refine ⟨-k,funext fun x => ?_⟩
  simp only [Pi.sub_apply,hk,Function.comp_apply]
  abel

omit [Nonempty X] in
theorem moving (g : G) (h : H) :
    (c.family.u h).MetricPull (c.family.u (g • h)) (d.pre g) := by
  obtain ⟨k,eq⟩ := d.offset g h
  have q := ((c.family.represents (g • base)).diff (c.family.represents (g • h))).shift k
  rw [eq] at q
  have pull := (d.background g).represented (d.hol g) (c.family.represents h) q
  intro i j y hy hz
  exact (congrFun (congrFun ((c.family.u (g • h)).shift_metric k) i) y).symm.trans
    (pull hy hz)

omit [Nonempty X] in
theorem metric (g : G) (h : H) :
    c.family.b.SegmentPull (c.family.u h) (c.family.u (g • base)) (c.family.u (g • h))
      (d.pre g) :=
  (d.background g).segmentPull (d.hol g) (d.moving g h)

omit [Nonempty X] in
theorem substitution (g : G) (f : X → ℝ) (hf : Continuous f) :
    (∫ x, f (d.pre g x) ∂(c.family.u (g • base)).probability ν) =
      ∫ x, f x ∂c.family.b.probability ν :=
  (d.background g).substitution ν (d.hol g) (d.bij g) f hf

theorem density (g : G) (h : H) (x : X) :
    c.model.F (g • h) x = c.model.F (g • base) x + c.model.F h (d.pre g x) :=
  (c.family.b.ratio_add (c.family.u (g • base)) (c.family.u (g • h)) x).trans
    (congrArg (_ + ·) ((d.metric g h).ratio_eq x))

variable (normal : ∀ h, c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0)
include normal

/-- The additive constant vanishes by the ordinary energy cocycle. -/
theorem potential (g : G) (h : H) (x : X) :
    c.family.φ (g • h) x = c.family.φ (g • base) x + c.family.φ h (d.pre g x) := by
  obtain ⟨k,e⟩ := d.offset g h
  let z := c.family.u (g • base)
  let v := c.family.u (g • h)
  have a₀ := c.family.represents (g • base)
  have a₁ := c.family.represents (g • h)
  have shifted (t) (ht : t ∈ Icc (0:ℝ) 1) (y) :
      z.ratio (z.segment (v.shift k) t) y =
        c.family.b.ratio (c.family.b.segment (c.family.u h) t) (d.pre g y) :=
    (z.ratio_segment_shift v _ ht y).trans ((d.metric g h).ratio t ht y)
  have a₂ := (a₀.diff a₁).shift k
  have t := (c.family.represents h).aubinMabuchi_pull a.cutoffs ν a₂ (d.pre g)
    e (d.substitution g) shifted
  rw [(a₀.diff a₁).aubinMabuchi_shift a.cutoffs ν, ← a₀.aubinMabuchi_cocycle a.cutoffs ν a₁,
    normal, normal, normal, sub_zero, zero_sub, neg_eq_zero] at t
  have point := congrFun e x
  rw [t, sub_zero] at point
  exact sub_eq_iff_eq_add'.mp point

theorem increment (g : G) (h : H) :
    c.model.mabuchi (g • h) - c.model.mabuchi (g • base) = c.model.mabuchi h := by
  have k := c.family.represents (g • base)
  have l := c.family.represents (g • h)
  have e : c.family.φ (g • h) - c.family.φ (g • base) = c.family.φ h ∘ d.pre g := by
    funext x
    rw [Pi.sub_apply, d.potential normal g h, add_sub_cancel_left]
    rfl
  exact (k.mabuchi_cocycle a.cutoffs ν l c.background).trans
    ((c.family.represents h).mabuchi_pull a.cutoffs ν (k.diff l) (d.pre g) e
      (d.substitution g) (d.metric g h).ratio (d.metric g h).ricci)

theorem invariant (lower : ∃ b, ∀ h, b ≤ c.model.mabuchi h) (g : G) (h : H) :
    c.model.mabuchi (g • h) = c.model.mabuchi h := by
  apply invariant_of_difference lower _ g h
  intro j x y
  rw [← sub_sub_sub_cancel_right (c.model.mabuchi (j • x))
    (c.model.mabuchi (j • y)) (c.model.mabuchi (j • base)), d.increment normal, d.increment normal]

end Pullback
end PCF.Flow.CoverModel
