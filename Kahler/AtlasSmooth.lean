module

public import Kahler.RealAtlas
import Kahler.HolomorphicLimit
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Smoothness of the underlying real atlas

A complex C¹ map on a finite-dimensional open set is smooth. Its difference
quotients converge locally uniformly by strict differentiability. The
holomorphic limit theorem gives local uniform convergence of their derivatives,
so each directional derivative is again complex C¹.
-/
@[expose] public section
namespace Kahler
open Filter Topology Metric
open scoped ContDiff

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} {f : E → F}

/-- Strict differentiability allows the base point to vary with the step. -/
theorem tendsto_directional_quotient (op : IsOpen U) (hf : ContDiffOn ℂ 1 f U)
    (v : E) {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝[≠] 0)) :
    TendstoLocallyUniformlyOn (fun n y => (s n)⁻¹ • (f (y + s n • v) - f y))
      (fun y => fderiv ℂ f y v) atTop U := by
  refine op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx => ?_
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hs' : Tendsto (fun p : ℕ × E => s p.1) l (𝓝[≠] 0) := hs.comp tendsto_fst
  have hy : Tendsto (fun p : ℕ × E => p.2) l (𝓝 x) := tendsto_snd
  have hz : Tendsto (fun p : ℕ × E => p.2 + s p.1 • v) l (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      hy.add ((hs'.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := v)))
  have strict := (hf.contDiffAt (op.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
  have err := strict.isLittleO.comp_tendsto (hz.prodMk_nhds hy)
  have small := err.trans_isBigO (k := fun p : ℕ × E => s p.1)
    (Asymptotics.isBigO_iff.mpr ⟨‖v‖, Eventually.of_forall fun p => by
      simp [norm_smul, mul_comm]⟩)
  have ct : ContinuousAt (fun y => fderiv ℂ f y v) x :=
    ((hf.continuousOn_fderiv_of_isOpen op le_rfl).continuousAt
      (op.mem_nhds hx)).clm_apply continuousAt_const
  refine (Uniform.tendsto_nhds_left.mp (ct.tendsto.comp hy)).uniformity_trans ?_
  apply Uniform.tendsto_nhds_right.mp
  rw [← tendsto_sub_nhds_zero_iff]
  apply small.tendsto_inv_smul_nhds_zero.congr'
  filter_upwards [hs'.eventually self_mem_nhdsWithin] with p hp
  have ne : s p.1 ≠ 0 := hp
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, smul_sub, inv_smul_smul₀ ne]

variable [FiniteDimensional ℂ E] [CompleteSpace F]

/-- Differentiating in any fixed direction preserves complex C¹ regularity. -/
theorem holomorphic_directional (op : IsOpen U) (hf : ContDiffOn ℂ 1 f U) (v : E) :
    ContDiffOn ℂ 1 (fun y => fderiv ℂ f y v) U := by
  intro x hx
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  have small : Tendsto (fun n => s n • v) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (hs.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := v))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.eventually (ball_mem_nhds _ (half_pos hr)))
  let V := ball x (r/2)
  have inside : V ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans sub
  let d (n : ℕ) := s (n + N)
  have shift (n) : Set.MapsTo (fun y => y + d n • v) V U := by
    intro y hy
    apply sub
    rw [mem_ball]
    refine (dist_triangle _ y x).trans_lt ?_
    rw [dist_self_add_left]
    have lt : ‖d n • v‖ < r/2 := mem_ball_zero_iff.mp (hN _ (Nat.le_add_left N n))
    exact (add_lt_add lt (mem_ball.mp hy)).trans_eq (add_halves r)
  let q (n : ℕ) (y : E) := (d n)⁻¹ • (f (y + d n • v) - f y)
  have reg (n) : ContDiffOn ℂ 1 (q n) V :=
    contDiffOn_const.smul ((hf.comp (contDiffOn_id.add contDiffOn_const) (shift n)).sub
      (hf.mono inside))
  have lim := (tendsto_directional_quotient op hf v (s := d)
    (hs.comp (tendsto_add_atTop_nat N))).mono inside
  obtain ⟨der, der_lim⟩ := holomorphic_limit_fderiv (f := q) isOpen_ball
    (fun n => (reg n).differentiableOn one_ne_zero) lim
  have dc := der_lim.continuousOn (Eventually.of_forall fun n =>
    (reg n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).frequently
  have local_reg : ContDiffOn ℂ 1 (fun y => fderiv ℂ f y v) V := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr ?_
    exact ⟨fun y hy => (der y hy).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr dc⟩
  exact (local_reg.contDiffAt (ball_mem_nhds _ (half_pos hr))).contDiffWithinAt

/-- All complex orders follow by differentiating in fixed directions. -/
theorem holomorphic_smooth (op : IsOpen U) (hf : ContDiffOn ℂ 1 f U) :
    ContDiffOn ℂ ∞ f U := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen op, contDiffOn_clm_apply]
    exact ⟨hf.differentiableOn one_ne_zero, by simp, fun v => ih (holomorphic_directional op hf v)⟩

end

namespace ComplexCover
open IsManifold
open scoped Manifold

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] (a : ComplexCover ι κ X)

theorem realAtlas_smooth :
    letI := a.realAtlas
    IsManifold 𝓘(ℝ, ι → ℂ) ∞ X := by
  let := a.realAtlas
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have op := ((a.e i).trans (a.e j).symm).open_source
  have reg : ContDiffOn ℂ 1 (a.tr i j) ((a.e i).trans (a.e j).symm).source :=
    fun y hy => ((a.transition i j y hy.1 hy.2).of_le (by norm_num)).contDiffWithinAt
  exact ((holomorphic_smooth op reg).restrict_scalars ℝ).mono fun _ hy => hy.1

theorem contMDiffOn_coord_smooth (i : κ) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) ∞ (a.e i).symm (a.e i).target := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  exact contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas (a.coord_mem_atlas i))

theorem contMDiffOn_param_smooth (i : κ) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) ∞ (a.e i) (a.e i).source := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  exact contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas (a.coord_mem_atlas i))

end ComplexCover
end Kahler
