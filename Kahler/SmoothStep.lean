module

public import Kahler.MongeAmpere.AffineMA
public import Kahler.ImplicitDensity

/-! # Spatial smoothness of an implicit metric and its affine segment

The affine Monge–Ampère theorem produces one smooth solution.
Uniqueness on chart sources transfers this regularity to any implicit
step without requiring equality of extensions outside the charts.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {φ : X → ℝ}

theorem Smooth.ratio (hb : b.Smooth) (hu : u.Smooth) : a.SmoothScalar (b.ratio u) :=
  fun i => b.smooth_ratio_of u (by simp) (hb i) (hu i)

/-- For t outside [0,1] the segment is defined to equal k. -/
theorem Smooth.segment (hk : k.Smooth) (hu : u.Smooth) (t : ℝ) :
    (k.segment u t).Smooth := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · intro i
    rw [k.segment_v u ht i]
    exact (contDiffOn_const.mul (hk i)).add (contDiffOn_const.mul (hu i))
  · rw [k.segment_of_notMem u ht]
    exact hk

variable [CompactSpace X] {s : ℝ}

/-- A step chosen by another construction has the same regularity. -/
theorem AffineMA.implicit_smooth (solve : b.AffineMA) (hb : b.Smooth)
    (h : b.Represents u φ) (hf : a.SmoothScalar φ) (hs : 0 < s)
    (step : k.Represents u (fun x => -s * b.ratio k x)) : k.Smooth := by
  obtain ⟨v, hv, he⟩ := solve.implicit_step_smooth hb h hf hs
  exact hv.of_represents (he.implicit_unique step hs).2 (fun _ => contDiffOn_const)

theorem AffineMA.implicit_segment_smooth (solve : b.AffineMA) (hb : b.Smooth)
    (h : b.Represents u φ) (hf : a.SmoothScalar φ) (hs : 0 < s)
    (step : k.Represents u (fun x => -s * b.ratio k x)) (t : ℝ) :
    (k.segment u t).Smooth :=
  (solve.implicit_smooth hb h hf hs step).segment (hb.of_represents h hf) t

end Kahler.ComplexCover.Potential
