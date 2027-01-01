module

public import Kahler.UpperClassical
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith

/-! # The Levi form of a real convex function

Subtract the supporting linear functional at the point and apply the
second derivative test. Only differentiability at that point is needed
for the supporting inequality.
-/

@[expose] public section
namespace Kahler
open Set Filter ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped Topology ComplexOrder

/-- Differentiate the convexity inequality along the half-open segment
starting at `x`. Neither endpoint has to lie in the interior. -/
theorem convexOn_fderiv_le_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x y : E} (cv : ConvexOn ℝ U f) (hx : x ∈ U) (hy : y ∈ U)
    (df : DifferentiableAt ℝ f x) : fderiv ℝ f x (y-x) ≤ f y - f x := by
  apply le_of_tendsto (df.hasFDerivAt.hasLineDerivAt (y-x)).tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h := cv.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have path : x + t • (y-x) = (1-t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub, add_sub_left_comm, add_comm]
  rw [smul_eq_mul, inv_mul_le_iff₀ ht.1, path]
  simp only [smul_eq_mul] at h
  linarith only [h]

/-- A continuous real linear functional has zero Levi form. -/
theorem ComplexHessian.gram_real_clm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V W : ι → E) (L : E →L[ℝ] ℝ) (x : E) :
    gram V W (complexify L) x = 0 := by
  have e : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have reg : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  ext i j : 1
  change dz (V i) (W i) (dbar (V j) (W j) (complexify L)) x = 0
  rw [dz, fderiv_dbar_real reg, fderiv_dbar_real reg, e]
  simp

theorem gram_posSemidef_of_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℝ} {x : ι → ℂ}
    (op : IsOpen U) (cv : ConvexOn ℝ U f) (hx : x ∈ U) (reg : ContDiffAt ℝ 2 f x) :
    (gram X Y (complexify f) x).PosSemidef := by
  let L := fderiv ℝ f x
  have hm : IsLocalMin (f - ⇑L) x := by
    filter_upwards [op.mem_nhds hx] with y hy
    have h : L (y-x) ≤ f y - f x :=
      convexOn_fderiv_le_sub cv hx hy (reg.differentiableAt (by decide))
    rw [map_sub] at h
    simp only [Pi.sub_apply]
    linarith only [h]
  have dl : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have p := gram_posSemidef_of_isLocalMin (u := f - ⇑L) (reg.sub dl) hm
  have e : complexify (f - ⇑L) = complexify f - complexify L :=
    funext fun _ => Complex.ofReal_sub _ _
  rwa [e, gram_sub X Y (contDiff_ofReal reg) (contDiff_ofReal dl),
    gram_real_clm, sub_zero] at p

end Kahler
