module

public import Kahler.LogInverseTrace
public import Kahler.TraceOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel

/-! # The logarithmic trace of an implicit Monge–Ampère step

The starting metric controls the Hessian of the new density by its
positivity alone. No comparison between the two metrics is used.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus Matrix Filter
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder Matrix.Norms.Operator Topology

variable {ι κ X₀ : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X₀]
  {a : ComplexCover ι κ X₀} {b u v : a.Potential} {t K : ℝ}

/-- A fixed rescaling of the inverse trace can be taken inside the logarithm. -/
theorem twice_log_trace (b v : a.Potential) (hn : 0 < Fintype.card ι) (ht : 0 < t) :
    a.Twice (fun x => Real.log (t * Wedge.trace (b.frame v x).w)) := by
  have h : a.Twice (fun x => Wedge.trace (b.frame v x).w) := by
    simp_rw [← frame_T_re]
    exact b.smooth_frame_T v
  intro i
  exact ((contDiffOn_const (c := t)).mul (h i)).log fun y _ =>
    (mul_pos ht ((b.frame v (a.e i y)).inverse_trace_pos hn)).ne'

variable (h : v.Represents u (fun x => -t * b.ratio v x))
include h

theorem Represents.implicit_metric {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    u.metric i y = v.metric i y - t • ComplexHessian.gram X Y (complexify (b.ratio v ∘ a.e i)) y := by
  have d := (smooth_complexify (b.smooth_ratio v i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)
  have l := gram_real_linear X Y (-t) 0 d d
  simp only [zero_mul, add_zero, zero_smul, neg_smul] at l
  have e := h.gram hy
  simp only [Function.comp_def] at l e
  rw [l] at e
  exact sub_eq_iff_eq_add.mp e.symm |>.trans (by simp only [Function.comp_def]; abel)

/-- The Ricci identity (2.8), without division by the step size. -/
theorem Represents.implicit_ricci {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    t • (v.chartRicci i y - b.chartRicci i y) = u.metric i y - v.metric i y := by
  rw [h.implicit_metric hy, gram_congr X Y (b.ratio_germ v hy),
    gram_sub X Y (v.smooth_logDet hy) (b.smooth_logDet hy)]
  unfold chartRicci
  simp only [smul_sub, smul_neg]
  abel

theorem Represents.implicit_hessian_le (x : X₀) (i : ι) :
    let s := b.frame v x
    t * s.hess s.F i ≤ s.a i := by
  intro s
  let c := b.coordinates v x
  have hy := (b.param_mem v x).self_of_nhds
  have pu : (u.metric _ _).PosDef := u.positive _ _ hy
  have p := pu.posSemidef.mul_mul_conjTranspose_same (jac c.map 0)
  obtain ⟨_, g, _⟩ := (b.frame_metric_germ v x).self_of_nhds
  have f := (b.frame_hessian_germ v (b.smooth_ratio v) x).self_of_nhds
  rw [h.implicit_metric hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← g, ← f, ← gram_congr X Y (b.frame_F v x)] at p
  change (ComplexHessian.gram s.X s.Y s.u s.x - t • ComplexHessian.gram s.X s.Y s.F s.x).PosSemidef at p
  rw [s.diag] at p
  have q := (Complex.nonneg_iff.mp (p.diag_nonneg (i := i))).1
  simpa only [Matrix.sub_apply, weights, diagonal_apply_eq, Matrix.smul_apply, Complex.sub_re,
    Complex.ofReal_re, Complex.smul_re, smul_eq_mul, sub_nonneg] using! q

theorem Represents.implicit_log_trace (hn : 0 < Fintype.card ι) (ht : 0 < t)
    (hK : 0 ≤ K) (x : X₀) (hr : ∀ i j, -K ≤ (b.frame v x).R i j) :
    -1 - ((Fintype.card ι : ℝ) - 1) * K * (t * Wedge.trace (b.frame v x).w) ≤
      t * v.laplacian (fun y => Real.log (t * Wedge.trace (b.frame v y).w)) x := by
  let L := fun y => Real.log (t * Wedge.trace (b.frame v y).w)
  have d : a.Twice L := b.twice_log_trace v hn ht
  rw [← b.frame_lap v d]
  refine (b.frame v x).lap_log_inverse_trace hn hK hr ht (h.implicit_hessian_le x)
    (b.smooth_pull v (by norm_num) d x) (Eventually.of_forall fun _ => Complex.conj_ofReal _)
    (c := (t⁻¹ : ℝ)) ?_
  filter_upwards [b.frame_T v x] with z hz
  rw [hz]
  let p := b.param v x z
  change Complex.exp (-(Real.log (t * Wedge.trace (b.frame v p).w) : ℝ) : ℂ) *
    (((b.frame v p).T 0).re : ℂ) = _
  rw [frame_T_re, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (mul_pos ht ((b.frame v p).inverse_trace_pos hn)),
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ ((b.frame v p).inverse_trace_pos hn).ne', mul_one]

end Kahler.ComplexCover.Potential
