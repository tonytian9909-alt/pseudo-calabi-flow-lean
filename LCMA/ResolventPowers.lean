module

public import LCMA.ContinuousResolvent
public import LCMA.L2Error

/-! # Iteration of the LCMA resolvent

All continuous inputs give a conservative contraction and solve the
equation in transposition at each step. For C² inputs the classical
shifted solve identifies every iterate with a C² representative.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "T" => continuousResolvent w ν p ht

theorem continuousResolvent_pow_mono (m : ℕ) : Monotone (T ^ m) := by
  rw [FunLike.coe_pow_eq_iterate]
  exact (continuousResolvent_mono w ν p ht).iterate m

theorem continuousResolvent_pow_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) (m : ℕ) :
    0 ≤ (T ^ m) f :=
  (map_zero _).symm.trans_le (continuousResolvent_pow_mono w ν p ht m hf)

theorem continuousResolvent_pow_const (c : ℝ) (m : ℕ) :
    (T ^ m) (ContinuousMap.const X c) = ContinuousMap.const X c := by
  rw [FunLike.coe_pow_eq_iterate]
  exact Function.iterate_fixed (continuousResolvent_const w ν p ht c) m

theorem continuousResolvent_pow_norm (m : ℕ) : ‖T ^ m‖ ≤ 1 :=
  (norm_pow_le T m).trans
    (pow_le_one₀ (norm_nonneg T) (continuousResolvent_norm w ν p ht))

theorem continuousResolvent_pow_le (f : C(X, ℝ)) (m : ℕ) : ‖(T ^ m) f‖ ≤ ‖f‖ :=
  ((T ^ m).le_of_opNorm_le (continuousResolvent_pow_norm w ν p ht m) f).trans_eq (one_mul _)

theorem continuousResolvent_pow_weak (f : C(X, ℝ)) (m : ℕ) :
    WeakApprox ν g t (J ((T ^ m) f)) (J ((T ^ (m+1)) f)) := by
  rw [weakApprox_iff_eq w ν p ht, pow_succ', mul_apply_eq_comp, continuousResolvent_toLp]

/-- The preserved mass is computed against the background probability,
since the generator already includes the density of the moving metric. -/
theorem continuousResolvent_pow_mass (f : C(X, ℝ)) (m : ℕ) :
    (∫ x, (T ^ m) f x ∂b.probability ν) = ∫ x, f x ∂b.probability ν := by
  have rep (u : C(X, ℝ)) : (∫ x, J u x ∂b.probability ν) = ∫ x, u x ∂b.probability ν :=
    integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) u)
  induction m with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ m ih =>
    exact (rep _).symm.trans (((continuousResolvent_pow_weak w ν p ht f m).mean.trans
      (rep _)).trans ih)

theorem continuousResolvent_step {f : C(X, ℝ)} (hf : a.Twice f) :
    a.Twice (T f) ∧ Approx g t f (T f) := by
  obtain ⟨v,⟨hv,eq⟩,_⟩ := Approx.exists_unique w ν p ht hf
  rw [continuousResolvent_classical w ν p ht f ⟨v,a.continuous_test hv⟩ hv eq]
  exact ⟨hv,eq⟩

theorem continuousResolvent_pow_twice {f : C(X, ℝ)} (hf : a.Twice f) (m : ℕ) :
    a.Twice ((T ^ m) f) := by
  induction m with
  | zero => rwa [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (continuousResolvent_step w ν p ht ih).1

theorem continuousResolvent_pow_eq {f : C(X, ℝ)} (hf : a.Twice f) (m : ℕ) (x : X) :
    (T ^ (m+1)) f x - (T ^ m) f x =
      t * (Real.exp (b.ratio g.val x) * g.val.laplacian ((T ^ (m+1)) f) x) := by
  rw [pow_succ', mul_apply_eq_comp]
  have step := continuousResolvent_step w ν p ht (continuousResolvent_pow_twice w ν p ht hf m)
  rw [sub_eq_iff_eq_add, add_comm]
  exact sub_eq_iff_eq_add.mp (step.2 x)

end LCMA
