module

public import Kahler.CoverUpperTrace
import Kahler.FormComparison
import Kahler.UpperClassical
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-! # Complex Hessian bounds from a supporting line

An upper support in the value of a second function yields an inequality
of Hermitian forms before any contraction with a metric. This works at
zeros of a cutoff and retains the derivative of each nonnegative power.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {u : a.Potential} {v f : M → ℝ} {L c : ℝ} {x : M}

theorem HessianUpperAt.mono (h : u.HessianUpperAt v c x) (le : c ≤ L) :
    u.HessianUpperAt v L x :=
  fun i y hy eq => MatrixCalculus.form_mono (h i y hy eq) (u.positive i y hy).posSemidef le

theorem HessianUpperAt.const (u : a.Potential) (c : ℝ) (x : M) :
    u.HessianUpperAt (fun _ => c) 0 x := by
  intro i y _ _
  have dzero (j : ι) : dbar (X j) (Y j) (fun _ : ι → ℂ => (c : ℂ)) = fun _ => 0 := by
    funext z
    simp [dbar]
  have zero : gram X Y (fun _ : ι → ℂ => (c : ℂ)) y = 0 := by
    ext j k : 1
    simp [gram, ComplexHessian.metric, dzero, dz]
  change (((0 : ℝ) : ℂ) • u.metric i y - gram X Y (fun _ : ι → ℂ => (c : ℂ)) y).PosSemidef
  rw [Complex.ofReal_zero, zero_smul, zero, sub_zero]
  exact Matrix.PosSemidef.zero

/-- Only the slope at the contact point is needed. The bound on the
supporting function may have either sign. -/
theorem HessianUpperAt.tangent (h : u.HessianUpperAt v L x)
    (v2 : a.Twice v) (f2 : a.Twice f) (hc : 0 ≤ c)
    (tan : ∀ᶠ y in 𝓝 x, f y ≤ f x + c * (v y - v x)) :
    u.HessianUpperAt f (c * L) x := by
  intro i y hy eq
  have dv := (v2 i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have df := (f2 i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have m : IsLocalMin (fun z => c * (v ∘ a.e i) z + (-1) * (f ∘ a.e i) z) y := by
    subst x
    filter_upwards [((a.e i).continuousAt hy).eventually tan] with z hz
    simp only [Function.comp_apply]
    linarith only [hz]
  have p := gram_posSemidef_of_isLocalMin
    ((contDiffAt_const.mul dv).add (contDiffAt_const.mul df)) m
  rw [gram_real_linear X Y c (-1) (contDiff_ofReal dv) (contDiff_ofReal df),
    neg_one_smul, ← sub_eq_add_neg] at p
  have sum := ((h i y hy eq).smul hc).add p
  rw [smul_sub, sub_add_sub_cancel] at sum
  rwa [Complex.ofReal_mul, mul_smul, Complex.coe_smul]

/-- Lower complex Hessian bound for all powers of a nonnegative function.
Bernoulli's inequality gives a tangent without division by the function. -/
theorem HessianUpperAt.neg_pow (h : u.HessianUpperAt (fun y => -f y) L x)
    (f2 : a.Twice f) (nn : ∀ y, 0 ≤ f y) (k : ℕ) :
    u.HessianUpperAt (fun y => -(f y ^ k)) ((k : ℝ) * f x ^ (k-1) * L) x := by
  refine h.tangent (fun i => (f2 i).neg) (fun i => ((f2 i).pow k).neg)
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (nn x) _)) (Eventually.of_forall fun y => ?_)
  have bound := pow_add_mul_le_add_pow (b := f y - f x) (nn x)
    (by linarith only [nn x, nn y]) k
  rw [add_sub_cancel] at bound
  linarith only [bound]

end Kahler.ComplexCover.Potential
