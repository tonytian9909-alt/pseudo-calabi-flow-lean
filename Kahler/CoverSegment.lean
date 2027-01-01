module

public import Kahler.NormalCover
public import Kahler.GramLinear
import Mathlib.Tactic.Abel

/-! # Affine segments of positive chart potentials

The endpoint potentials may have different pluriharmonic gauges. Their
convex combination has the corresponding combination of gauge differences.
Only the lemmas on `Represents` require a global potential difference.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter ComplexHessian ComplexCoordinates Set
open PotentialChart (complexify)
open scoped Topology ComplexOrder

namespace ComplexHessian
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (U V : ι → E) {x : E}

theorem gram_real_linear (s t : ℝ) {v w : E → ℝ}
    (hv : ContDiffAt ℝ 2 (complexify v) x) (hw : ContDiffAt ℝ 2 (complexify w) x) :
    gram U V (complexify fun z => s * v z + t * w z) x =
      s • gram U V (complexify v) x + t • gram U V (complexify w) x := by
  have h : (complexify fun z => s * v z + t * w z) =
      fun z => (s : ℂ) * complexify v z + (t : ℂ) * complexify w z := by
    funext z
    simp only [complexify, Complex.ofReal_add, Complex.ofReal_mul]
  rw [h, gram_linear U V s t hv hw]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

end ComplexHessian

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {φ : M → ℝ}
  {i j : κ} {y : ι → ℂ} {r : ℝ}

private theorem gauge_smooth (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    ContDiffAt ℝ 2 (b.localPotential i - b.localPotential j ∘ a.tr i j) y := by
  have ht : ContDiffAt ℝ 4 (a.tr i j) y := (a.transition i j y hi hj).restrict_scalars ℝ
  exact ((b.smooth_at hi).sub ((b.smooth_at (a.tr_mem hj)).comp y ht)).of_le (by norm_num)

def segmentOn (r : ℝ) (hr : r ∈ Icc 0 1) : a.Potential where
  v i z := (1 - r) * b.v i z + r * u.v i z
  smooth i := (contDiffOn_const.mul (b.smooth i)).add (contDiffOn_const.mul (u.smooth i))
  positive i y hy := by
    rw [gram_real_linear X Y (1-r) r ((b.smooth_at hy).of_le (by norm_num))
      ((u.smooth_at hy).of_le (by norm_num))]
    rcases hr.2.eq_or_lt with h | h
    · simpa only [h, sub_self, zero_smul, zero_add, one_smul] using u.positive i y hy
    exact ((b.positive i y hy).smul (sub_pos.mpr h)).add_posSemidef
      ((u.positive i y hy).posSemidef.smul hr.1)
  gauge i j y hi hj := by
    have h := gram_linear X Y (↑(1-r) : ℂ) r (b.gauge_smooth hi hj) (u.gauge_smooth hi hj)
    simp only [localPotential, b.gauge i j y hi hj, u.gauge i j y hi hj,
      smul_zero, add_zero] at h
    refine Eq.trans ?_ h
    congr 2
    funext z
    simp only [complexify, Pi.sub_apply, Function.comp_apply,
      Complex.ofReal_add, Complex.ofReal_mul, mul_sub, add_sub_add_comm]

/-- The affine segment on the closed unit interval, extended by the
first endpoint elsewhere. No differentiability of the extension is used. -/
def segment (r : ℝ) : a.Potential :=
  if hr : r ∈ Icc (0 : ℝ) 1 then b.segmentOn u r hr else b

theorem segment_of_notMem (hr : r ∉ Icc 0 1) : b.segment u r = b := by
  rw [segment, dite_eq_right hr]

theorem segment_v (hr : r ∈ Icc 0 1) (i : κ) :
    (b.segment u r).v i = fun y => (1-r) * b.v i y + r * u.v i y := by
  rw [segment, dite_eq_left hr]
  rfl

theorem eq_of_v {b u : a.Potential} (h : b.v = u.v) : b = u := by
  cases b
  cases u
  cases h
  rfl

@[simp] theorem segment_zero : b.segment u 0 = b := by
  apply eq_of_v
  funext i y
  simp [b.segment_v u (left_mem_Icc.mpr zero_le_one)]

@[simp] theorem segment_one : b.segment u 1 = u := by
  apply eq_of_v
  funext i y
  simp [b.segment_v u (right_mem_Icc.mpr zero_le_one)]

theorem segment_metric (hr : r ∈ Icc 0 1) (hy : y ∈ (a.e i).source) :
    (b.segment u r).metric i y = b.metric i y + r • (u.metric i y - b.metric i y) := by
  unfold metric localPotential
  rw [b.segment_v u hr, gram_real_linear X Y (1-r) r ((b.smooth_at hy).of_le (by norm_num))
    ((u.smooth_at hy).of_le (by norm_num)), sub_smul, one_smul, smul_sub]
  abel

variable {b u}

theorem Represents.segment (h : b.Represents u φ) (hr : r ∈ Icc 0 1) :
    b.Represents (b.segment u r) (r • φ) := by
  intro i z hz
  simp only [b.segment_v u hr, Pi.smul_apply, smul_eq_mul, ← h i z hz, sub_mul, one_mul, mul_sub]
  abel

theorem Represents.smooth (h : b.Represents u φ) (i : κ) :
    ContDiffOn ℝ 4 (φ ∘ a.e i) (a.e i).source :=
  ((u.smooth i).sub (b.smooth i)).congr fun y hy => (h i y hy).symm

theorem Represents.gram (h : b.Represents u φ) (hy : y ∈ (a.e i).source) :
    gram X Y (complexify (φ ∘ a.e i)) y = u.metric i y - b.metric i y := by
  have he : complexify (φ ∘ a.e i) =ᶠ[𝓝 y] u.localPotential i - b.localPotential i := by
    filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
    exact (congrArg Complex.ofReal (h i z hz).symm).trans (Complex.ofReal_sub _ _)
  refine Eq.trans ?_ (gram_sub X Y ((u.smooth_at hy).of_le (by norm_num))
    ((b.smooth_at hy).of_le (by norm_num)))
  exact gram_congr _ _ he

end ComplexCover.Potential
end Kahler
