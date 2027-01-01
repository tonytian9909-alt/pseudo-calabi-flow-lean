module

public import Kahler.GradientActionChart
public import Kahler.Energy.Futaki
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Divergence of a fixed gradient field under a change of volume

For Z = gradₖ u / 2 the initial divergence is Δₖu. On replacing the
volume by exp(F) times this volume the divergence becomes Δₖu + ZF.
Only the final statement requires an infinitesimal scalar action.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {u f g F : M → ℝ}

omit [DecidableEq ι] in
private theorem twice_weight (hf : a.Twice f) (hg : a.Twice g) (hF : a.Twice F) (c : ℝ) :
    a.Twice (fun x => Real.exp (F x) * (f x * (g x - c))) :=
  fun i => (hF i).exp.mul ((hf i).mul ((hg i).sub contDiffOn_const))

/-- Apply the real product and chain rules in a fixed chart. Both sides
of the resulting identity use half the Riemannian directional derivative. -/
theorem gradientAction_weight (hu : a.Twice u) (hf : a.Twice f) (hg : a.Twice g)
    (hF : a.Twice F) (c : ℝ) (x : M) :
    k.gradientAction u (fun y => Real.exp (F y) * (f y * (g y - c))) x =
      Real.exp (F x) * (k.gradientAction u f x * (g x - c) +
        f x * (k.gradientAction u g x + (g x - c) * k.gradientAction u F x)) := by
  let i := a.index x
  let y := a.point x
  let v := k.chartMetricGradient u i y
  have d {z : M → ℝ} (hz : a.Twice z) : DifferentiableAt ℝ (z ∘ a.e i) y :=
    ((hz i).contDiffAt ((a.e i).open_source.mem_nhds (a.point_mem x))).differentiableAt
      (by norm_num)
  have eq := k.gradientAction_point hu (twice_weight hf hg hF c) x
  change fderiv ℝ (fun z => Real.exp ((F ∘ a.e i) z) *
    ((f ∘ a.e i) z * ((g ∘ a.e i) z - c))) y v = _ at eq
  rw [fderiv_fun_mul (d hF).exp ((d hf).fun_mul ((d hg).sub_const c)), fderiv_exp (d hF),
    fderiv_fun_mul (d hf) ((d hg).sub_const c), fderiv_sub_const] at eq
  change Real.exp ((F ∘ a.e i) y) * ((f ∘ a.e i) y * fderiv ℝ (g ∘ a.e i) y v +
    ((g ∘ a.e i) y - c) * fderiv ℝ (f ∘ a.e i) y v) +
    ((f ∘ a.e i) y * ((g ∘ a.e i) y - c)) *
      (Real.exp ((F ∘ a.e i) y) * fderiv ℝ (F ∘ a.e i) y v) = _ at eq
  simp only [i,y,v,Function.comp_apply, point_eq, k.gradientAction_point hu hg,
    k.gradientAction_point hu hf, k.gradientAction_point hu hF] at eq
  linarith only [eq]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

theorem gradientAction_integral (hu : a.Twice u) (hf : a.Twice f) :
    (∫ x, k.gradientAction u f x + f x * k.laplacian u x ∂k.probability ν) = 0 := by
  have int {v : M → ℝ} (hv : Continuous v) : Integrable v (k.probability ν) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₁ := int ((a.continuous_test hu).mul (k.continuous_laplacian hf))
  have i₂ := int ((a.continuous_test hf).mul (k.continuous_laplacian hu))
  have i₃ := int (k.continuous_gradientAction hu hf)
  have cross : (∫ x, u x * k.laplacian f x ∂k.probability ν) =
      ∫ x, f x * k.laplacian u x ∂k.probability ν := by
    simp only [probability,integral_smul_measure,k.integral_laplacian_symm hf hu w ν]
  have h := k.mean_lap w ν (show a.Twice (u * f) from fun i => (hu i).mul (hf i))
  simp_rw [k.laplacian_product hu hf] at h
  erw [integral_add (i₁.add i₂) (i₃.const_mul 2), integral_add i₁ i₂, integral_const_mul] at h
  erw [integral_add i₃ i₂]
  simp only [Pi.mul_apply] at h ⊢
  rw [cross] at h
  linarith only [h]

variable {k} {b : a.Potential} {φ : M → ℝ}

theorem Represents.gradientAction_divergence (rep : k.Represents b φ)
    (hu : a.Twice u) (hf : a.Twice f) (hg : a.Twice g) (c : ℝ) :
    (∫ x, k.gradientAction u f x * (g x - c) + f x * (k.gradientAction u g x +
      (g x - c) * (k.laplacian u x + k.gradientAction u (k.ratio b) x)) ∂b.probability ν) = 0 := by
  rw [rep.probability_ratio w ν, integral_exp_density (k.continuous_ratio b)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (k.gradientAction_integral w ν hu (twice_weight hf hg (k.smooth_ratio b) c))
  dsimp only
  rw [k.gradientAction_weight hu hf hg (k.smooth_ratio b)]
  ring

/-- The two remaining conditions are pointwise identities. The divergence
formula accepts a different additive constant in either potential. -/
theorem Represents.liePotential (rep : k.Represents b φ) (hu : a.Twice u) (θ : a.Test4)
    (hs : ∀ x, b.scalarVariation θ x = k.gradientAction u b.scalarCurvature x)
    (hd : ∀ x, b.laplacian θ.val x = k.laplacian u x + k.gradientAction u (k.ratio b) x) :
    b.LiePotential ν (k.gradientAction u) θ := by
  refine ⟨hs, fun f g hf hg c => ?_⟩
  simp_rw [hd]
  exact rep.gradientAction_divergence w ν hu hf hg c

end Kahler.ComplexCover.Potential
