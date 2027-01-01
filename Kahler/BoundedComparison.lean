module

public import Kahler.BoundedClassical
public import Kahler.EuclideanSymbol
import Kahler.EuclideanMaximum
import Kahler.Parabolic.ParabolicBarrier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniqueness on the whole Euclidean space

The solution furnished by the spatial Schauder theorem need not have
compact support. Compare bounded solutions using a quadratic barrier.
Only the time derivative from the left is used at the terminal time.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set

variable {d : ℕ} {β : ℝ}
local notation "W" => EuclideanSpace ℝ (Fin d)

variable {A : EuclideanSpace ℝ (Fin d) → Hess (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
  {v w f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The spatial penalty costs at most twice its coefficient times
the operator norm. The Euclidean inner product has norm at most one. -/
theorem Uniform.penalty (ha : Uniform β A) {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    {ε : ℝ} (he : 0 < ε) {x : W}
    (hm : ∀ y, g y - ε * ‖y‖^2 ≤ g x - ε * ‖x‖^2) :
    A x (fderiv ℝ (fderiv ℝ g) x) ≤ 2 * ε * ‖A x‖ := by
  let H := fderiv ℝ (fderiv ℝ g) x
  let I : Hess W := innerSL ℝ
  have sym : ∀ a b, H a b = H b a := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have symI (a b : W) : I a b = I b a := real_inner_comm b a
  have diag (a : W) : I a a = ‖a‖^2 := real_inner_self_eq_norm_sq a
  have sign := ha.nonpos x (H - (2*ε) • I) (by
    intro a b
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [sym a b, symI a b]) (by
      intro a
      simp only [_root_.sub_apply, _root_.smul_apply,
        smul_eq_mul, diag, sub_nonpos]
      exact hessian_le_of_maximum hg hm a)
  rw [map_sub, map_smul, smul_eq_mul, sub_nonpos] at sign
  apply sign.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_abs_self _).trans (((A x).le_opNorm I).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_innerSL_le ℝ (E := W))))

theorem BoundedClassical.nonpos (p : BoundedClassical A v 0) (ha : Uniform β A)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : W) : v t x ≤ 0 := by
  obtain ⟨M,hm,cap,_⟩ := ha.2
  obtain ⟨B,bound⟩ := p.bounded
  let K := 2 * M + 1
  have hk : 0 ≤ K := by unfold K; positivity
  by_contra! hp
  obtain ⟨ε,he,r,hr,z,peak⟩ := positive_barrier_max p.cont
    (fun s hs y => (le_abs_self _).trans (bound s hs y))
    (fun y => (congrFun p.initial y).le) hk ht hp
  have hr' := Ioc_subset_Icc_self hr
  have upper := ha.penalty (p.spatial r hr) he (x := z)
    (fun y => (sub_le_sub_iff_right _).mp (peak r hr' y))
  have der := p.equation r hr z
  rw [Pi.zero_apply, Pi.zero_apply, add_zero] at der
  have dt : HasDerivWithinAt (fun s => ε*K*s) (ε*K) (Icc 0 1) r := by
    simpa using ((hasDerivAt_id' r).const_mul (ε*K)).hasDerivWithinAt (s := Icc 0 1)
  have lower := left_slope_nonneg hr' hr.1 ((der.sub_const (ε * ‖z‖^2)).sub dt)
    (fun s hs => peak s hs z)
  have upper' := upper.trans (mul_le_mul_of_nonneg_left (cap z) (by positivity))
  unfold K at lower
  linarith only [he,lower,upper']

theorem BoundedClassical.unique (p : BoundedClassical A v f) (q : BoundedClassical A w f)
    (ha : Uniform β A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : v t = w t := by
  funext x
  exact le_antisymm (sub_nonpos.mp ((p.difference q).nonpos ha ht x))
    (sub_nonpos.mp ((q.difference p).nonpos ha ht x))

end Kahler.Schauder
