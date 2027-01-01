module

public import Kahler.CoverLaplacian
public import Kahler.CoverLength
public import Kahler.CoverVolume

/-! # Subtraction of a spatial constant from a Kähler potential

Shifting every chart representative by the same constant preserves
the overlap differences. The identities for the metric and the scalar
operators hold on their full domains, including outside chart sources.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian MeasureTheory Filter
open PotentialChart (complexify)

variable {ι : Type*}

theorem ComplexHessian.gram_complexify_sub_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U V : ι → E) (f : E → ℝ) (c : ℝ) :
    gram U V (complexify (fun z => f z - c)) = gram U V (complexify f) := by
  funext z
  apply gram_congr_const U V (c := -(c : ℂ))
  exact Eventually.of_forall fun y => (Complex.ofReal_sub (f y) c).trans (sub_eq_add_neg _ _)

namespace ComplexCover.Potential
variable {κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) (c : ℝ)

/-- The normalization is common to the entire cover. -/
def shift : a.Potential where
  v i z := u.v i z - c
  smooth i := (u.smooth i).sub contDiffOn_const
  positive i y hy := by
    rw [gram_complexify_sub_const]
    exact u.positive i y hy
  gauge i j y hi hj := by
    have e : complexify (fun z => u.v i z - c) -
        complexify (fun z => u.v j z - c) ∘ a.tr i j =
        complexify (u.v i) - complexify (u.v j) ∘ a.tr i j := by
      funext z
      simp only [Pi.sub_apply, complexify, Function.comp_apply, Complex.ofReal_sub,
        sub_sub_sub_cancel_right]
    rw [e]
    exact u.gauge i j y hi hj

theorem shift_v (i : κ) (z : ι → ℂ) : (u.shift c).v i z = u.v i z - c := rfl

/-- This additive form can be used directly in the normal coordinate construction. -/
theorem shift_localPotential (i : κ) :
    (u.shift c).localPotential i = fun z => u.localPotential i z + -(c : ℂ) :=
  funext fun z => (Complex.ofReal_sub (u.v i z) c).trans (sub_eq_add_neg _ _)

variable {b u} in
theorem Represents.shift {φ : M → ℝ} (h : b.Represents u φ) (c : ℝ) :
    b.Represents (u.shift c) (fun x => φ x - c) := by
  intro i y hy
  rw [shift_v, sub_right_comm, h i y hy]

theorem shift_metric : (u.shift c).metric = u.metric :=
  funext fun i => gram_complexify_sub_const X Y (u.v i) c

theorem shift_ratio : b.ratio (u.shift c) = b.ratio u := by
  funext x
  rw [ratio, ratio, shift_metric]

theorem shift_laplacian_op : (u.shift c).laplacian = u.laplacian := by
  funext f x
  simp only [laplacian, chartLap, shift_metric]

theorem laplacian_sub_const (f : M → ℝ) :
    u.laplacian (fun x => f x - c) = u.laplacian f := by
  funext x
  unfold laplacian chartLap
  rw [← gram_complexify_sub_const X Y (f ∘ a.e (a.index x)) c]
  rfl

theorem shift_laplacian (d : ℝ) (f : M → ℝ) :
    (u.shift c).laplacian (fun x => f x - d) = u.laplacian f := by
  rw [shift_laplacian_op, laplacian_sub_const]

theorem shift_length : (u.shift c).length = u.length := by
  funext f x
  simp only [length, chartNormSq, shift_metric]

theorem shift_density : (u.shift c).density = u.density := by
  funext i z
  simp only [density, shift_metric]

theorem shift_volume [MeasurableSpace M] [BorelSpace M] [Countable κ]
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : (u.shift c).volume ν = u.volume ν := by
  apply u.volume_unique
  intro i
  rw [volume_chart, shift_density]

end ComplexCover.Potential
end Kahler
