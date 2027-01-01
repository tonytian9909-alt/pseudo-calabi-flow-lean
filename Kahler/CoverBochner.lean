module

public import Kahler.GradientSquare
public import Kahler.FormGradient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bochner's formula on a complex cover

All derivatives at a point use one normal chart. Write the first-order
pairing as a difference of scalar Laplacians to obtain a global formula
without any continuity requirement on the choice of normal frames.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter
open PotentialChart (complexify)
open scoped Matrix.Norms.Operator Topology ComplexOrder ComplexConjugate RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f g : M → ℝ}

/-- Norm squared of the pure covariant Hessian of a scalar. -/
def pureHessian (f : M → ℝ) (x : M) : ℝ :=
  (b.frame b x).pureEnergy (b.pull b f x)

theorem pureHessian_nonneg (f : M → ℝ) (x : M) : 0 ≤ b.pureHessian f x :=
  (b.frame b x).pureEnergy_nonneg _

theorem frame_mixedEnergy (hf : a.Twice f) (x : M) :
    (b.frame b x).mixedEnergy (b.pull b f x) = b.hessianPair f f x := by
  let s := b.frame b x
  let F := b.pull b f x
  let H := gram X Y F 0
  have herm : H.IsHermitian := by
    ext i j : 1
    exact conj_metric X Y (b.smooth_pull b (by norm_num) hf x)
      (fun _ => Complex.conj_ofReal _) j i
  have e := (b.frame_hessian_germ b hf x).self_of_nhds
  dsimp only at e
  rw [(b.coordinates b x).center] at e
  obtain ⟨ha,_,hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show s.g₀ 0 = 1 from s.base] at hg
  have h := trace_adjoint_re H
  rw [herm.eq] at h
  have eq := relativePair_change ha hg e e
  rw [relativePair, inv_one, one_mul, mul_one] at eq
  rw [s.mixedEnergy_eq (b.smooth_pull b (by norm_num) hf x)]
  exact h.symm.trans eq

theorem laplacian_product (hf : a.Twice f) (hg : a.Twice g) (x : M) :
    b.laplacian (f * g) x = f x * b.laplacian g x + g x * b.laplacian f x +
      2 * (b.frame b x).normalPairing (b.pull b f x) (b.pull b g x) := by
  have reg : a.Twice (f * g) := fun i => (hf i).mul (hg i)
  have e : b.pull b (f * g) x = fun y => b.pull b f x y * b.pull b g x y := by
    ext y
    simp only [pull, complexify, Function.comp_apply, Pi.mul_apply, Complex.ofReal_mul]
  rw [← b.frame_normalLap b reg, ← b.frame_normalLap b hf, ← b.frame_normalLap b hg, e]
  have real (v : M → ℝ) : ∀ᶠ y in 𝓝 0, conj (b.pull b v x y) = b.pull b v x y :=
    Eventually.of_forall fun _ => Complex.conj_ofReal _
  have h := ScalarHessian.lap_mul X Y (fun _ => 1) (b.smooth_pull b (by norm_num) hf x)
    (b.smooth_pull b (by norm_num) hg x) (real f) (real g)
  rw [b.pull_center, b.pull_center, Complex.ofReal_re, Complex.ofReal_re] at h
  simpa only [NormalPair.normalLap, NormalPair.normalPairing, Wedge.metric, one_mul] using! h

theorem twice_gradEnergy (h : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) :
    a.Twice (b.gradEnergy f) := by
  have e : (fun z => ((b.frame b z).normSq (b.pull b f z) 0).re) = b.gradEnergy f :=
    funext (b.frame_normSq_swap b (fun i => (h i).of_le (by norm_num)))
  rw [← e]
  exact b.smooth_frame_normSq b h

theorem frame_lap_gradient (h : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) (x : M) :
    (b.frame b x).normalLap ((b.frame b x).normSq (b.pull b f x)) =
      b.laplacian (b.gradEnergy f) x := by
  have h₁ (i) := (h i).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hh := b.frame_normSq b h₁ x
  have e : (fun z => ((b.frame b z).normSq (b.pull b f z) 0).re) = b.gradEnergy f :=
    funext (b.frame_normSq_swap b h₁)
  rw [e] at hh
  rw [← b.frame_normalLap b (b.twice_gradEnergy h), ← (b.frame b x).complexLap_re,
    ← (b.frame b x).complexLap_re, NormalPair.complexLap, NormalPair.complexLap,
    NormalPair.traceBase, NormalPair.traceBase, show (b.frame b x).x = 0 from rfl,
    gram_congr (b.frame b x).X (b.frame b x).Y hh]

theorem frame_ricciGradient (hf : a.Twice f) (x : M) :
    (b.frame b x).contract (b.pull b f x) ((b.frame b x).ricci (b.frame b x).g₀) =
      b.formGradient (Form.ricci b) f x := by
  have h₁ (i) := (hf i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have e := congrArg MixedGradient.tensor (b.frame_gradient_germ b h₁ x).self_of_nhds
  rw [MixedGradient.tensor_mulVec, (b.coordinates b x).center] at e
  obtain ⟨ha,_,hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show (b.frame b x).g₀ 0 = 1 from (b.frame b x).base] at hg
  have eq := relativePair_change ha hg (b.frame_ricci b x).2 e
  rw [relativePair, inv_one, one_mul, mul_one, trace_mul_comm] at eq
  exact eq

/-- A pointwise version suited to integration. The only fourth-order
terms are scalar Laplacians in the original metric. -/
theorem bochner (v : a.Test4) (x : M) :
    let q := b.laplacian v.val
    b.pureHessian v.val x = b.laplacian (b.gradEnergy v.val) x -
      b.laplacian (v.val * q) x + v.val x * b.laplacian q x +
      q x ^ 2 - b.hessianPair v.val v.val x - b.formGradient (Form.ricci b) v.val x := by
  have hv : a.Twice v.val := fun i => (v.property i).of_le (by norm_num)
  have hv₃ i := (v.property i).of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hq : a.Twice (b.laplacian v.val) :=
    b.smooth_laplacian le_rfl (fun i => (v.property i).of_le (by norm_num))
  let s := b.frame b x
  let F := b.pull b v.val x
  have first : s.normalPairing F (s.complexLap F) =
      s.normalPairing F (b.pull b (b.laplacian v.val) x) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z => ⟪s.component F i s.x, z⟫) (dz_congr _ _ (b.frame_complexLap b hv x))
  have id := s.bochner (b.smooth_pull b (by norm_num) hv₃ x)
  rw [first, b.frame_lap_gradient hv₃, b.frame_mixedEnergy hv, b.frame_ricciGradient hv] at id
  dsimp only
  rw [b.laplacian_product hv hq, id, pureHessian]
  ring

end Kahler.ComplexCover.Potential
