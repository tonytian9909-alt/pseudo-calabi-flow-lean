module

public import Kahler.SmoothPotential
import Mathlib.Tactic.NormNum

/-! # Reindexing and biholomorphic changes of parameters on a complex cover

The retained charts must still cover the base. Reparametrization need
not be compatible across overlaps: the new transitions are conjugated
by the two corresponding maps. The original pluriharmonic differences
are pulled back as functions, with no new choice of gauge.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify)
open scoped Topology ContDiff ComplexOrder

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

structure Rechart (a : ComplexCover ι κ M) (J : Type*) where
  old : J → κ
  change : J → W ≃ₜ W
  hol : ∀ j, ContDiff ℂ ∞ (change j)
  inv : ∀ j, ContDiff ℂ ∞ (change j).symm
  covers : ∀ x, ∃ j, x ∈ (a.e (old j)).target

namespace Rechart
variable (r : a.Rechart J) {i : J} {y : ι → ℂ}

def atlas : ComplexCover ι J M where
  e i := (r.change i).transOpenPartialHomeomorph (a.e (r.old i))
  covers := r.covers
  transition i j y hi hj :=
    ((r.inv j).of_le (by simp)).contDiffAt.comp _
      ((a.transition (r.old i) (r.old j) (r.change i y) hi hj).comp y
        ((r.hol i).of_le (by simp)).contDiffAt)

theorem mem (hy : y ∈ (r.atlas.e i).source) :
    r.change i y ∈ (a.e (r.old i)).source := hy

theorem apply (i : J) (y : W) : r.atlas.e i y = a.e (r.old i) (r.change i y) := rfl

theorem transition (i j : J) (y : W) :
    r.change j (r.atlas.tr i j y) = a.tr (r.old i) (r.old j) (r.change i y) :=
  (r.change j).apply_symm_apply _

theorem smooth {φ : M → ℝ} (h : a.SmoothScalar φ) : r.atlas.SmoothScalar φ :=
  fun i => (h (r.old i)).comp ((r.hol i).restrict_scalars ℝ).contDiffOn fun _ hy => r.mem hy

variable [DecidableEq ι]

theorem unit (i : J) (y : W) : IsUnit (jac (r.change i) y).det :=
  jac_left_unit ((r.inv i).differentiable (by simp) _)
    ((r.hol i).differentiable (by simp) _) (Eventually.of_forall (r.change i).symm_apply_apply)

def pull (b : a.Potential) : r.atlas.Potential where
  v i := b.v (r.old i) ∘ r.change i
  smooth i := (b.smooth (r.old i)).comp (((r.hol i).of_le (by simp)).restrict_scalars ℝ).contDiffOn
    fun _ hy => r.mem hy
  positive i y hi := by
    change (gram X Y (b.localPotential (r.old i) ∘ r.change i) y).PosDef
    rw [gram_pullback ((r.hol i).of_le (by simp)).contDiffAt
      ((b.smooth_at (r.mem hi)).of_le (by norm_num))]
    exact PosDef.mul_mul_conjTranspose_same (b.positive _ _ (r.mem hi))
      (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr (r.unit i y)))
  gauge i j y hi hj := by
    let f := b.localPotential (r.old i) - b.localPotential (r.old j) ∘ a.tr (r.old i) (r.old j)
    have hj' : a.e (r.old i) (r.change i y) ∈ (a.e (r.old j)).target := hj
    have ht := a.transition _ _ _ (r.mem hi) hj'
    have d : ContDiffAt ℝ 2 f (r.change i y) := by
      refine ((b.smooth_at (r.mem hi)).sub ?_).of_le (by norm_num)
      exact (b.smooth_at (a.tr_mem hj')).comp _ (ht.restrict_scalars ℝ)
    have eq : complexify (b.v (r.old i) ∘ r.change i) -
        complexify (b.v (r.old j) ∘ r.change j) ∘ r.atlas.tr i j = f ∘ r.change i := by
      funext z
      simp only [complexify, Function.comp_apply, Pi.sub_apply, r.transition, f]
      rfl
    rw [eq, gram_pullback ((r.hol i).of_le (by simp)).contDiffAt d]
    have zero : gram X Y f (r.change i y) = 0 := b.gauge _ _ _ (r.mem hi) hj'
    rw [zero, mul_zero, zero_mul]

theorem pull_smooth {b : a.Potential} (hb : b.Smooth) : (r.pull b).Smooth :=
  fun i => (hb (r.old i)).comp ((r.hol i).restrict_scalars ℝ).contDiffOn fun _ hy => r.mem hy

theorem represents {b u : a.Potential} {φ : M → ℝ} (h : b.Represents u φ) :
    (r.pull b).Represents (r.pull u) φ := fun _ _ hy => h _ _ (r.mem hy)

theorem metric (b : a.Potential) (hy : y ∈ (r.atlas.e i).source) :
    (r.pull b).metric i y =
      jac (r.change i) y * b.metric (r.old i) (r.change i y) * (jac (r.change i) y)ᴴ :=
  gram_pullback (f := r.change i) (z := y) (b := b.localPotential (r.old i))
    ((r.hol i).of_le (by simp)).contDiffAt ((b.smooth_at (r.mem hy)).of_le (by norm_num))

theorem ratio (b u : a.Potential) : (r.pull b).ratio (r.pull u) = b.ratio u := by
  funext x
  have h := r.atlas.point_mem x
  rw [← r.atlas.point_eq x, (r.pull b).ratio_eq (r.pull u) h, r.apply, b.ratio_eq u (r.mem h)]
  exact congrArg Complex.re (logDet_sub_congruence (r.metric u h) (r.metric b h)
    ((r.pull u).metric_det_pos h).ne' ((r.pull b).metric_det_pos h).ne')

end Rechart
end Kahler.ComplexCover
