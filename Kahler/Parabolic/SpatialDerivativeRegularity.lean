module

public import Kahler.Parabolic.SpatialDerivativeLimit
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Ring

/-! # From uniform directional estimates to Fréchet regularity

Additivity of the directional differential follows by taking a quotient
along a broken line. The same uniform remainder estimate then proves
Fréchet differentiability, including when the direction varies.
-/
@[expose] public section
noncomputable section
namespace Kahler.Spatial
open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {α K : ℝ} {x : E} {f : E → ℝ} {k : ℕ}

omit [NormedSpace ℝ E] in
theorem Zero.continuousOn (h : Zero α U f K) (ha : 0 < α) : ContinuousOn f U := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have td : Tendsto (fun y => y-x) (𝓝[U] x) (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := U) (a := x))).sub_const x
  have small : Tendsto (fun y => K * ‖y-x‖ ^ α) (𝓝[U] x) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow ha.ne', mul_zero] using
      (td.norm.rpow_const (.inr ha.le)).const_mul K
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun _ hy => h.holder _ hy _ hx) small

private theorem scaled (v : E) : ∃ r : ℝ, ∃ z : E, ‖z‖ ≤ 1 ∧ v = r • z := by
  by_cases hv : v = 0
  · exact ⟨0, 0, by simp, by simp [hv]⟩
  exact ⟨‖v‖, ‖v‖⁻¹ • v, (norm_smul_inv_norm (𝕜 := ℝ) hv).le,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm⟩

private theorem Bound.line (h : Bound α U K (k+1) f) (hx : x ∈ U) (v : E) :
    HasLineDerivAt ℝ f (lineDeriv ℝ f x v) x v := by
  obtain ⟨r,z,hz,rfl⟩ := scaled v
  obtain ⟨g,d,_⟩ := h.2 z hz
  have hd := (d x hx).smul r
  rw [hd.lineDeriv]
  exact hd

private theorem Bound.moving (h : Bound α U K (k+1) f) (op : IsOpen U) (hc : Convex ℝ U)
    (ha : 0 < α) (hk : 0 ≤ K) (hx : x ∈ U) (v w : E) :
    Tendsto (fun ρ => quotient f w ρ (x + ρ • v)) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ f x w)) := by
  obtain ⟨r,z,hz,rfl⟩ := scaled w
  obtain ⟨g,d,b⟩ := h.2 z hz
  let w := r • z
  let G := fun y => r * g y
  have reg (y) (hy : y ∈ U) : HasLineDerivAt ℝ f (G y) y w := (d y hy).smul r
  have bound : Zero α U G (|r| * K) := by
    refine ⟨fun y hy => ?_, fun y hy a hy' => ?_⟩
    · change |r * g y| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (b.zero.sup y hy) (abs_nonneg _)
    · change |r * g y - r * g a| ≤ _
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (b.zero.holder _ hy _ hy') (abs_nonneg _)
  have td (a : E) : Tendsto (fun ρ : ℝ => ρ • a) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul, id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))).smul_const a
  have lim : Tendsto (fun ρ => x + ρ • v) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    simpa only [add_zero] using (td v).const_add x
  have small : Tendsto (fun ρ : ℝ => |r| * K * ‖ρ • w‖ ^ α) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow ha.ne', mul_zero] using
      ((td w).norm.rpow_const (.inr ha.le)).const_mul (|r| * K)
  rw [(reg x hx).lineDeriv]
  have cont := (bound.continuousOn ha).continuousAt (op.mem_nhds hx)
  have rem : Tendsto (fun ρ => quotient f w ρ (x + ρ • v) - G (x + ρ • v))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [eventually_mem_nhdsWithin, lim.eventually (op.mem_nhds hx),
      (lim.add (td w)).eventually (op.mem_nhds (by rwa [add_zero]))] with ρ hr hy hy'
    exact bound.remainder ha (mul_nonneg (abs_nonneg _) hk) reg
      (Fits.of_convex hc hy hy') hr
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using!
    rem.add (cont.tendsto.comp lim)

theorem Bound.differentiableAt [FiniteDimensional ℝ E] (h : Bound α U K (k+1) f)
    (op : IsOpen U) (hc : Convex ℝ U) (ha : 0 < α) (hk : 0 ≤ K) (hx : x ∈ U) :
    DifferentiableAt ℝ f x := by
  let D : E →ₗ[ℝ] ℝ := {
    toFun := lineDeriv ℝ f x
    map_add' := by
      intro v w
      refine tendsto_nhds_unique (h.line hx (v+w)).tendsto_slope_zero ?_
      refine ((h.line hx v).tendsto_slope_zero.add
        (h.moving op hc ha hk hx v w)).congr' (Eventually.of_forall fun ρ => ?_)
      simp only [quotient, smul_add, smul_eq_mul, add_assoc]
      ring
    map_smul' := fun r v => ((h.line hx v).smul r).lineDeriv }
  refine ⟨D.toContinuousLinearMap, hasFDerivAt_iff_tendsto.mpr ?_⟩
  have td : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, id_eq] using (tendsto_id (x := 𝓝 x)).sub_const x
  have small : Tendsto (fun y => K * ‖y-x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow ha.ne', mul_zero] using
      (td.norm.rpow_const (.inr ha.le)).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ small
  filter_upwards [op.mem_nhds hx] with y hy
  by_cases e : y = x
  · simp [e, Real.zero_rpow ha.ne']
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
  let v := ‖y-x‖⁻¹ • (y-x)
  have hv : ‖v‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr e)).le
  have eq : ‖y-x‖ • v = y-x := smul_inv_smul₀ hn _
  obtain ⟨g,d,b⟩ := h.2 v hv
  have fit : Fits U x v ‖y-x‖ := Fits.of_convex hc hx (by rwa [eq, add_sub_cancel])
  have ind := b.zero.remainder ha hk d fit hn
  have gval : g x = ‖y-x‖⁻¹ * D.toContinuousLinearMap (y-x) := by
    rw [← (d x hx).lineDeriv]
    exact D.toContinuousLinearMap.map_smul ‖y-x‖⁻¹ (y-x)
  rw [quotient, eq, add_sub_cancel, gval, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at ind
  exact ind

theorem Bound.contDiffOn [FiniteDimensional ℝ E] (h : Bound α U K k f)
    (op : IsOpen U) (hc : Convex ℝ U) (ha : 0 < α) (hk : 0 ≤ K) :
    ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr (h.zero.continuousOn ha)
  | succ k ih =>
    have hd (x) (hx : x ∈ U) := h.differentiableAt op hc ha hk hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp,
      contDiffOn_clm_apply.mpr fun v => ?_⟩
    obtain ⟨r,z,hz,rfl⟩ := scaled v
    obtain ⟨g,d,b⟩ := h.2 z hz
    exact ((ih b).const_smul r).congr fun y hy =>
      ((hd y hy).hasFDerivAt.hasLineDerivAt _).lineDeriv.symm.trans ((d y hy).smul r).lineDeriv

end Kahler.Spatial
