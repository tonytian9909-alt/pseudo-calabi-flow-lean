module

public import Kahler.HolderSpaces.LittleHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel

/-! # Extending a positive coefficient field to the entire coordinate space

A scalar cutoff interpolates between the field and the identity. Only the
values on the support of the cutoff enter the Hölder difference estimate.
No extension of a Kähler potential or uniform ellipticity bound on the
original open chart is needed.
-/
@[expose] public section
namespace Kahler
open Set Function
open scoped Matrix.Norms.Operator ComplexOrder

private theorem cutoff_holder {W B : Type*} [MetricSpace W] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {β : ℝ} (hp : 0 < β) (lt : β < 1)
    {θ : W → ℝ} (rng : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {L : NNReal} (lip : LipschitzWith L θ)
    {f : W → B} {M H : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ H) (cap : ∀ x, ‖f x‖ ≤ M)
    (inc : ∀ x ∈ support θ, ∀ y ∈ support θ, ‖f x - f y‖ ≤ dist x y ^ β * H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖θ x • f x - θ y • f y‖ ≤ C * dist x y ^ β := by
  let A := max (L : ℝ) 1
  have ha : 1 ≤ A := le_max_right _ _
  have diff (x y : W) : |θ x - θ y| ≤ A * dist x y ^ β := by
    rcases le_total (dist x y) 1 with h | h
    · rw [← Real.dist_eq]
      exact (lip.dist_le_mul x y).trans (mul_le_mul (le_max_left _ _)
        (Real.self_le_rpow_of_le_one dist_nonneg h lt.le) dist_nonneg (zero_le_one.trans ha))
    · have one : |θ x - θ y| ≤ 1 := by
        exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (rng y).1).trans (rng x).2,
          (sub_le_self _ (rng x).1).trans (rng y).2⟩
      exact one.trans (one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow h hp.le))
  refine ⟨H + A * M, add_nonneg hh (mul_nonneg (zero_le_one.trans ha) hm), ?_⟩
  intro x y
  wlog h : θ x ≤ θ y generalizing x y
  · rw [norm_sub_rev, dist_comm]
    exact this y x (le_of_not_ge h)
  have left : ‖θ x • (f x - f y)‖ ≤ H * dist x y ^ β := by
    rcases (rng x).1.eq_or_lt with z | p
    · rw [← z, zero_smul, norm_zero]
      exact mul_nonneg hh (Real.rpow_nonneg dist_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p, mul_comm H]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rng x).2).trans
      (inc x p.ne' y (p.trans_le h).ne')
  have right : ‖(θ x - θ y) • f y‖ ≤ A * M * dist x y ^ β := by
    rw [norm_smul, Real.norm_eq_abs, mul_right_comm A]
    exact mul_le_mul (diff x y) (cap y) (norm_nonneg _) ((abs_nonneg _).trans (diff x y))
  rw [add_mul, show θ x • f x - θ y • f y =
    θ x • (f x - f y) + (θ x - θ y) • f y by rw [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans (add_le_add left right)

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "W" => I → ℂ
local notation "Mat" => Matrix I I ℂ

theorem extend_positive_field {D : Set W} [CompactSpace ↥D] {β : ℝ}
    (hp : 0 < β) (lt : β < 1) (g : Little.Space β ↥D Mat)
    (pos : ∀ x, (Little.ev x g).PosDef) {K : Set W} (hc : IsCompact K)
    (sub : K ⊆ interior D) :
    ∃ A : W → Mat, (∀ x : D, x.val ∈ K → A x = Little.ev x g) ∧
      (∀ x, (A x).PosDef) ∧ HasCompactSupport (A - fun _ => 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖A x - A y‖ ≤ C * dist x y ^ β := by
  classical
  obtain ⟨θ,sm,ran,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hc.isClosed sub
  have rng (x : W) : θ x ∈ Icc (0 : ℝ) 1 := ran (mem_range_self x)
  have inside : support θ ⊆ D := supp.subset.trans interior_subset
  have compact : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact compact inside) sm (by simp)
  let f (x : W) : Mat := if h : x ∈ D then Little.ev ⟨x,h⟩ g - 1 else 0
  have val (x : W) (h : x ∈ D) : f x = Little.ev ⟨x,h⟩ g - 1 := dite_eq_left h
  refine ⟨fun x => 1 + θ x • f x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [(one x).mp hx, one_smul, val x x.property, add_sub_cancel]
  · intro x
    dsimp only
    rcases (rng x).1.eq_or_lt with z | p
    · rw [← z, zero_smul, add_zero]
      exact Matrix.PosDef.one
    have h := inside (show x ∈ support θ from p.ne')
    rw [val x h, show (1 : Mat) + θ x • (Little.ev ⟨x,h⟩ g - 1) =
      θ x • Little.ev ⟨x,h⟩ g + (1 - θ x) • (1 : Mat) by
        rw [smul_sub, sub_smul, one_smul]; abel]
    exact ((pos _).smul p).add_posSemidef (Matrix.PosSemidef.one.smul
      (sub_nonneg.mpr (rng x).2))
  · apply HasCompactSupport.of_support_subset_isCompact compact
    intro x hx
    by_contra h
    have z := notMem_support.mp (mt (@inside x) h)
    exact hx (by simp [z])
  · have cap (x : W) : ‖f x‖ ≤ ‖g‖ + ‖(1 : Mat)‖ := by
      by_cases h : x ∈ D
      · rw [val x h]
        exact (norm_sub_le _ _).trans (add_le_add_left (Little.norm_ev_le _ _) _)
      simp only [f, dite_eq_right h, norm_zero]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    obtain ⟨C,nn,inc⟩ := cutoff_holder hp lt rng lip
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg g) cap (by
        intro x hx y hy
        rw [val x (inside hx), val y (inside hy), sub_sub_sub_cancel_right]
        exact Little.norm_sub_le g _ _)
    exact ⟨C,nn,fun x y => by rw [add_sub_add_left_eq_sub]; exact inc x y⟩

end Kahler
