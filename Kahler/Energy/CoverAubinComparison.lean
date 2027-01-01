module

public import Kahler.Energy.CoverAubinGreen
public import Kahler.CoverMomentEnergy
import Kahler.CofactorFrame
import Mathlib.Tactic.Abel

/-! # Monotonicity of the volume-weighted Dirichlet form

In a common diagonal frame the coefficient in each direction is the
product of the eigenvalues in the other directions. This gives the
power n−1, including the empty product in complex dimension one.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory ComplexCoordinates MatrixCalculus ScalarHessian
open scoped ComplexOrder Matrix.Norms.Operator RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ f : M → ℝ} {θ : ℝ}

theorem eigenvalue_ge (lower : ∀ i y, y ∈ (a.e i).source →
    (u.metric i y - θ • b.metric i y).PosSemidef) (x : M) (i : ι) :
    θ ≤ (b.frame u x).a i := by
  let s := b.frame u x
  obtain ⟨_, hg, hb⟩ := (b.frame_metric_germ u x).self_of_nhds
  have hy : (b.coordinates u x).map 0 ∈ (a.e (a.index x)).source := by
    rw [(b.coordinates u x).center]
    exact a.point_mem x
  have h := (lower _ _ hy).mul_mul_conjTranspose_same (jac (b.coordinates u x).map 0)
  rw [Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← hg, ← hb] at h
  change (s.g s.x - θ • s.g₀ s.x).PosSemidef at h
  have e := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  simpa [NormalPair.g, NormalPair.g₀, s.base, s.diag, weights, Complex.smul_re, s] using e

theorem cofactor_ge (ht : 0 ≤ θ) (lower : ∀ i y, y ∈ (a.e i).source →
    (u.metric i y - θ • b.metric i y).PosSemidef) (x : M) (i : ι) :
    θ ^ (Fintype.card ι - 1) ≤ Real.exp (b.ratio u x) * (b.frame u x).w i := by
  let s := b.frame u x
  have ef : s.F s.x = (b.ratio u x : ℂ) :=
    (b.frame_F u x).eq_of_nhds.trans (b.pull_center u _ x)
  have prod : (∏ j, s.a j) = Real.exp (b.ratio u x) := by
    rw [← s.density_prod, s.density_exp, ef, Complex.ofReal_re]
  have h := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (fun _ _ => ht)
    (fun j _ => eigenvalue_ge lower x j)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h
  rw [← prod, ← Finset.prod_erase_mul _ s.a (Finset.mem_univ i), NormalPair.w,
    mul_inv_cancel_right₀ (s.pos i).ne']
  exact h

theorem gradEnergy_compare (ht : 0 ≤ θ) (lower : ∀ i y, y ∈ (a.e i).source →
    (u.metric i y - θ • b.metric i y).PosSemidef) (f : M → ℝ) (x : M) :
    θ ^ (Fintype.card ι - 1) * b.gradEnergy f x ≤
      Real.exp (b.ratio u x) * u.gradEnergy f x := by
  let s := b.frame u x
  rw [← b.length_energy, ← u.length_energy, b.length_reference u, b.length_moving u,
    MovingSlice.frameLength, MovingSlice.frameLength,
    Real.sq_sqrt (gradientSquare_nonneg _ _ _ s.reference.w_nonneg _ _),
    Real.sq_sqrt (gradientSquare_nonneg _ _ _ s.w_nonneg _ _)]
  simp only [gradientSquare, Wedge.metric, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc, ← mul_assoc, real_inner_self_eq_norm_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [NormalPair.w, NormalPair.reference, inv_one, mul_one] using
    cofactor_ge ht lower x i

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
theorem Represents.dirichlet_compare (h : b.Represents u φ) (hf : a.Twice f)
    (ht : 0 ≤ θ) (lower : ∀ i y, y ∈ (a.e i).source →
      (u.metric i y - θ • b.metric i y).PosSemidef) :
    θ ^ (Fintype.card ι - 1) * b.dirichlet ν f ≤ u.dirichlet ν f := by
  rw [dirichlet, dirichlet, h.probability_ratio w ν,
    integral_exp_density (b.continuous_ratio _), ← integral_const_mul]
  apply integral_mono _ _ (gradEnergy_compare ht lower f)
  · exact (continuous_const.mul (b.continuous_gradEnergy hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((b.continuous_ratio _).rexp.mul
      (u.continuous_gradEnergy hf)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

include w in
theorem Represents.segment_compare (h : b.Represents u φ) (hf : a.Twice f)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hθ : 0 ≤ θ) (lo : θ * t ≤ s) (hi : θ * (1 - t) ≤ 1 - s) :
    θ ^ (Fintype.card ι - 1) * (b.segment u t).dirichlet ν f ≤
      (b.segment u s).dirichlet ν f := by
  have e : (b.segment u t).Represents (b.segment u s) (s • φ - t • φ) := by
    intro i z hz
    rw [Pi.sub_apply, ← h.segment hs i z hz, ← h.segment ht i z hz]
    abel
  apply e.dirichlet_compare w ν hf hθ
  intro i y hy
  rw [b.segment_metric u hs hy, b.segment_metric u ht hy]
  have eq : b.metric i y + s • (u.metric i y - b.metric i y) -
      θ • (b.metric i y + t • (u.metric i y - b.metric i y)) =
      (s - θ * t) • u.metric i y + (1 - s - θ * (1 - t)) • b.metric i y := by
    simp only [mul_sub, mul_one, sub_smul, one_smul, smul_add, smul_sub, smul_smul]
    abel
  rw [eq]
  exact ((u.positive i y hy).posSemidef.smul (sub_nonneg.mpr lo)).add
    ((b.positive i y hy).posSemidef.smul (sub_nonneg.mpr hi))

end Kahler.ComplexCover.Potential
