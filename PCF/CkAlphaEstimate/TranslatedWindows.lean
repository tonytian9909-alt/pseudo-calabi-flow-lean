module

public import PCF.CkAlphaEstimate.SchauderBootstrap
public import PCF.CkAlphaEstimate.HigherOrderWindows
public import Kahler.Diagonal
import Mathlib.Tactic.Linarith

/-! # From the local bootstrap to the translated-window criterion

The determinant controls the inverse eigenvalues once a trace bound
has been fixed. The analytic hypotheses for the spatial upgrade are
the two *linear* interior estimates in HigherLocal. No high derivative
of the evolving potential enters the initial data.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial Set Metric ContinuationEstimates
open scoped ComplexOrder

variable {H M κ : Type*} {d : Equation H M} {a : Norms H d.n}
  {size : ℕ → H → ℝ} {e : H → ℝ}

/-- The chart comparison observable e measures both eigenvalues and
their reciprocals, in the fixed reference frame. -/
structure Spectrum (d : Equation H M) (a : Norms H d.n) (e : H → ℝ) where
  lam : H → M → Fin d.n → ℝ
  positive : ∀ h x i, 0 < lam h x i
  product : ∀ h x, ∏ i, lam h x i = Real.exp (d.F h x)
  trace : ∀ A, ∃ S : ℝ, ∀ h, a.potential a.α h ≤ A → ∀ x, ∑ i, lam h x i ≤ S
  compare : ∀ h C, (∀ x i, lam h x i ≤ C ∧ (lam h x i)⁻¹ ≤ C) → e h ≤ C

theorem Spectrum.determinant (s : Spectrum d a e) (B A : ℝ) :
    ∃ D : ℝ, ∀ h, (∀ x, |d.F h x| ≤ B) → a.potential a.α h ≤ A → e h ≤ D := by
  obtain ⟨S, bound⟩ := s.trace A
  refine ⟨max S (Real.exp B * S ^ (d.n-1)), fun h hf hu => s.compare h _ fun x i => ?_⟩
  have hp := s.positive h x
  have tr := bound h hu x
  have nn := Finset.sum_nonneg (s := Finset.univ) fun j _ => (hp j).le
  refine ⟨(Finset.single_le_sum (fun j _ => (hp j).le)
    (Finset.mem_univ i)).trans (tr.trans (le_max_left _ _)), ?_⟩
  refine (Diagonal.reciprocal hp (s.product h x) i).trans
    (le_trans ?_ (le_max_right _ _))
  exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hf x)))
    (pow_le_pow_left₀ nn tr _) (pow_nonneg nn _) (Real.exp_pos _).le

/-- Coordinate and norm identifications. On the outer balls, u is
a total potential and p the signed local pressure after an optional
constant shift. The inner balls must still cover the manifold. The
estimate for p is only zeroth order. -/
structure Patches (κ : Type*) (d : Equation H M) (a : Norms H d.n)
    (size : ℕ → H → ℝ) (e : H → ℝ) where
  u : H → κ → Scalar d.n
  p : H → κ → Scalar d.n
  m : ℝ
  c2 : ∀ A : ℝ, ∃ K : ℝ, ∀ h, a.potential a.α h ≤ A →
    ∀ i, Bound a.α (ball 0 2) K 2 (u h i)
  pressure : ∀ B A : ℝ, ∃ D : ℝ, ∀ φ I, d.solution φ I → ∀ t ∈ interior I,
    (∀ x, |d.F (φ t) x| ≤ B) → a.potential a.α (φ t) ≤ A →
    ∀ i, ∀ x ∈ ball 0 2, |p (φ t) i x| ≤ D
  frame : ∀ D : ℝ, ∃ R : Range d.n, ∀ h, e h ≤ D → ∀ i, Slice R (ball 0 2) (u h i)
  flow : ∀ φ I, d.solution φ I → ∀ (R : Range d.n) (J : Set ℝ), J ⊆ interior I →
    ∀ i, (∀ t ∈ J, Slice R (ball 0 2) (u (φ t) i)) →
      Classical R (ball 0 2) J m (fun t => u (φ t) i) (fun t => p (φ t) i)
  read : ∀ k C, ∃ K, ∀ h, (∀ i, Bound a.α (ball 0 1) C (k+2) (u h i)) → size k h ≤ K

variable (w : Patches κ d a size e) (s : Spectrum d a e)
  (ell : Elliptic d.n a.α) (par : Parabolic d.n a.α)

include w s ell par

/-- Quantitative spatial form of Proposition 5.37. The constants for
all translates are selected before the solution and start time. -/
theorem Patches.spatial (B A L ε : ℝ) (hl : 0 < L) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ I, d.solution φ I → ∀ r, Ico r (r+L) ⊆ I →
      (∀ t ∈ Ico r (r+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico r (r+L), a.potential a.α (φ t) ≤ A) →
      ∀ t ∈ Ico (r+ε) (r+L), ∀ i, Bound a.α (ball 0 1) C (k+2) (w.u (φ t) i) := by
  obtain ⟨E, det⟩ := s.determinant B A
  obtain ⟨R, frame⟩ := w.frame E
  obtain ⟨K, init⟩ := w.c2 A
  obtain ⟨D, pressure⟩ := w.pressure B A
  obtain ⟨C, hc, step⟩ := bootstrap ell par a.α_pos R K D w.m 2 L hl k 1 ε
    zero_lt_one one_lt_two he
  refine ⟨C, hc, ?_⟩
  intro φ I sol r sub hf hu t ht i
  have inside : Ioo r (r+L) ⊆ interior I :=
    interior_maximal (Ioo_subset_Ico_self.trans sub) isOpen_Ioo
  have geometry (z : ℝ) (hz : z ∈ Ioo r (r+L)) :=
    frame (φ z) (det _ (hf z (Ioo_subset_Ico_self hz)) (hu z (Ioo_subset_Ico_self hz))) i
  exact step r (r+L) (by linarith) _ _ (w.flow φ I sol R _ inside i geometry)
    (fun z hz => pressure φ I sol z (inside hz) (hf z (Ioo_subset_Ico_self hz))
      (hu z (Ioo_subset_Ico_self hz)) i)
    (fun z hz => init _ (hu z (Ioo_subset_Ico_self hz)) i) t ht

theorem Patches.interiorSmoothing : ContinuationEstimates.External.InteriorSmoothing d a size := by
  intro B A L ε hl he k
  obtain ⟨C, _, bound⟩ := w.spatial s ell par B A L ε hl he k
  obtain ⟨K, read⟩ := w.read k C
  exact ⟨K, fun φ I sol r sub hf hu t ht => read _ (bound φ I sol r sub hf hu t ht)⟩

theorem Patches.higher : ContinuationEstimates.Higher d a size e :=
  ⟨w.interiorSmoothing s ell par, s.determinant⟩

end PCF.ParabolicTheory.Higher
