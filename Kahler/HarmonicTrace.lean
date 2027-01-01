module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Ring

/-! # Approximation on a circle by entire harmonic functions

The real parts of complex monomials restrict to the real Fourier modes
on the circle. Their span is an algebra on the boundary, since the
normalized coordinate times its conjugate equals one there.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Metric InnerProductSpace
open scoped ComplexConjugate Pointwise

namespace HarmonicTrace

private def mode (r : ℝ) (a : ℂ) (n : ℕ) : C(sphere (0 : ℂ) r, ℝ) :=
  ⟨fun z => (a * ((z : ℂ) / r) ^ n).re,
    (continuous_const.mul ((continuous_subtypeVal.div_const (r : ℂ)).pow n)).re⟩

private def modes (r : ℝ) : Set C(sphere (0 : ℂ) r, ℝ) :=
  {f | ∃ a n, f = mode r a n}

private theorem re_product (a b : ℂ) :
    a.re * b.re = (1/2 : ℝ) * ((a * b).re + (a * conj b).re) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem product {r : ℝ} (hr : 0 < r) (a b : ℂ) {m n : ℕ} (hn : n ≤ m) :
    mode r a m * mode r b n =
      (1/2 : ℝ) • (mode r (a*b) (m+n) + mode r (a*conj b) (m-n)) := by
  ext z
  let w := (z : ℂ) / (r : ℂ)
  have unit : w * conj w = 1 := by
    have hw : ‖w‖ = 1 := by
      unfold w
      rw [norm_div, mem_sphere_zero_iff_norm.mp z.property,
        Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
    rw [Complex.mul_conj',hw,Complex.ofReal_one,one_pow]
  have cancel : w ^ m * conj w ^ n = w ^ (m-n) := by
    calc
      _ = w ^ (m-n) * (w * conj w) ^ n := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      _ = _ := by rw [unit, one_pow, mul_one]
  change (a * w^m).re * (b * w^n).re =
    (1/2 : ℝ) * ((a*b * w^(m+n)).re + (a*conj b * w^(m-n)).re)
  rw [re_product, map_mul, map_pow, pow_add, ← cancel,
    mul_mul_mul_comm a (w^m) b, mul_mul_mul_comm a (w^m) (conj b)]

private theorem mode_mem (r : ℝ) (a : ℂ) (n : ℕ) :
    mode r a n ∈ Submodule.span ℝ (modes r) :=
  Submodule.subset_span ⟨a,n,rfl⟩

private def algebra {r : ℝ} (hr : 0 < r) : Subalgebra ℝ C(sphere (0 : ℂ) r, ℝ) := by
  let S := Submodule.span ℝ (modes r)
  have one : (1 : C(sphere (0 : ℂ) r, ℝ)) ∈ S := by
    rw [show (1 : C(sphere (0 : ℂ) r, ℝ)) = mode r 1 0 by ext; simp [mode]]
    exact mode_mem _ _ _
  have closed : S * S ≤ S := by
    unfold S
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_,⟨a,m,rfl⟩,_,⟨b,n,rfl⟩,rfl⟩
    change mode r a m * mode r b n ∈ S
    rcases le_total n m with hn | hm
    · rw [product hr a b hn]
      exact S.smul_mem _ (S.add_mem (mode_mem _ _ _) (mode_mem _ _ _))
    · rw [mul_comm, product hr b a hm]
      exact S.smul_mem _ (S.add_mem (mode_mem _ _ _) (mode_mem _ _ _))
  exact S.toSubalgebra one fun _ _ hx hy => closed (Submodule.mul_mem_mul hx hy)

private theorem separates {r : ℝ} (hr : 0 < r) : (algebra hr).SeparatesPoints := by
  intro x y hxy
  have ne : (x : ℂ) / r ≠ (y : ℂ) / r := fun eq =>
    hxy (Subtype.ext ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr hr.ne')).mp eq))
  by_cases h : ((x : ℂ) / r).re = ((y : ℂ) / r).re
  · have hi : ((x : ℂ) / r).im ≠ ((y : ℂ) / r).im := fun e => ne (Complex.ext h e)
    refine ⟨_,⟨mode r Complex.I 1, mode_mem _ _ _,rfl⟩,?_⟩
    simpa [mode,Complex.mul_re] using hi
  · refine ⟨_,⟨mode r 1 1, mode_mem _ _ _,rfl⟩,?_⟩
    simpa [mode] using h

private theorem extend {r : ℝ} {g : C(sphere (0 : ℂ) r, ℝ)}
    (hg : g ∈ Submodule.span ℝ (modes r)) :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h Set.univ ∧ ∀ z : sphere (0 : ℂ) r, h z = g z := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,n,rfl⟩ := hg
    refine ⟨fun z => (a * (z / r) ^ n).re, fun z _ => ?_,fun _ => rfl⟩
    have an : AnalyticAt ℂ (fun w : ℂ => a * (w / r) ^ n) z :=
      analyticAt_const.mul ((analyticAt_id.div_const (c := (r : ℂ))).pow n)
    exact an.harmonicAt_re
  | zero => exact ⟨fun _ => 0, harmonicOnNhd_const 0, fun _ => rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf,ef⟩ := h₁
    obtain ⟨g,hg,eg⟩ := h₂
    exact ⟨f+g, hf.add hg,fun z => congrArg₂ (· + ·) (ef z) (eg z)⟩
  | smul c _ _ h =>
    obtain ⟨f,hf,ef⟩ := h
    exact ⟨c • f, hf.const_smul,fun z => congrArg (c • ·) (ef z)⟩

end HarmonicTrace

/-- Approximate continuous real boundary data uniformly by the
restriction of a harmonic function on the entire complex plane. -/
theorem exists_harmonic_approximation {r : ℝ} (hr : 0 < r)
    (f : C(sphere (0 : ℂ) r, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h Set.univ ∧
      ∀ z : sphere (0 : ℂ) r, |h z - f z| ≤ ε := by
  obtain ⟨g,near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (HarmonicTrace.algebra hr) (HarmonicTrace.separates hr) f f.continuous ε he
  obtain ⟨h,hh,eq⟩ := HarmonicTrace.extend (g := g.val) g.property
  exact ⟨h,hh,fun z => by simpa only [eq, Real.norm_eq_abs] using (near z).le⟩

end Kahler
