module

public import Kahler.LinearizedPotential
public import Kahler.CompactRicci
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuous Hermitian forms on a complex cover

Two forms are contracted against two inverse metrics. The scalar is
continuous in fixed charts. To prove positivity and Cauchy–Schwarz
we only choose a unitary frame at one point.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MatrixCalculus
variable {G H K A G' H' K' : Matrix ι ι ℂ}

theorem relativePair_change (ha : IsUnit A.det) (hg : G' = A * G * Aᴴ)
    (hh : H' = A * H * Aᴴ) (hk : K' = A * K * Aᴴ) :
    relativePair G' H' K' = relativePair G H K := by
  have hi : Aᴴ * (G')⁻¹ * A = G⁻¹ := by rw [hg, inv_congruence ha]
  rw [relativePair, relativePair, hk, trace_congruence, hh, ← hi]
  simp only [mul_assoc]

theorem relativePair_comm (G H K : Matrix ι ι ℂ) :
    relativePair G H K = relativePair G K H := by
  rw [relativePair, relativePair, mul_assoc _ _ K, trace_mul_comm, mul_assoc _ _ H]

theorem relativePair_nonneg (ha : IsUnit A.det) (hg : 1 = A * G * Aᴴ)
    (hh : H.IsHermitian) : 0 ≤ relativePair G H H := by
  have e : (A * H * Aᴴ)ᴴ = A * H * Aᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hh.eq, mul_assoc]
  rw [← relativePair_change ha hg (H := H) (K := H) rfl rfl, relativePair,
    inv_one, one_mul, mul_one]
  have t := trace_adjoint_re (A * H * Aᴴ)
  rw [e] at t
  rw [t]
  positivity

theorem relativePair_sq_le (ha : IsUnit A.det) (hg : 1 = A * G * Aᴴ)
    (hh : H.IsHermitian) (hk : K.IsHermitian) :
    relativePair G H K ^ 2 ≤ relativePair G H H * relativePair G K K := by
  have p (t : ℝ) : 0 ≤ relativePair G H H * (t*t) + (2*relativePair G H K)*t +
      relativePair G K K := by
    have h := relativePair_nonneg ha hg ((hh.smul (show IsSelfAdjoint (t : ℂ) by simp [IsSelfAdjoint])).add hk)
    have e := relativePair_comm G H K
    simp only [relativePair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul] at h e ⊢
    rw [← e] at h
    linarith only [h]
  have d := discrim_le_zero p
  unfold discrim at d
  linarith only [d]

end MatrixCalculus

namespace ComplexCover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}

namespace Form

def ricci (b : a.Potential) : a.Form where
  coeff := b.chartRicci
  cont := b.continuous_chartRicci
  herm _ _ := b.chartRicci_hermitian
  change := b.chartRicci_transition

def diff (H K : a.Form) : a.Form where
  coeff i := H.coeff i - K.coeff i
  cont i := (H.cont i).sub (K.cont i)
  herm i y hy := (H.herm i y hy).sub (K.herm i y hy)
  change hi hj := by
    rw [Pi.sub_apply, Pi.sub_apply, mul_sub, sub_mul, H.change hi hj, K.change hi hj]

def contraction (H K : a.Form) (b : a.Potential) (x : M) :=
  relativePair (b.metric (a.index x) (a.point x)) (H.coeff (a.index x) (a.point x))
    (K.coeff (a.index x) (a.point x))

variable (H K : a.Form) (b : a.Potential)

theorem contraction_chart {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    H.contraction K b (a.e i y) = relativePair (b.metric i y) (H.coeff i y) (K.coeff i y) := by
  have hj := a.mem (a.e i y)
  exact (relativePair_change (a.tr_unit hy hj) (b.congruence hy hj) (H.change hy hj)
    (K.change hy hj)).symm

theorem continuous_contraction : Continuous (H.contraction K b) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let i := a.index x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr
  have hy := a.point_mem x
  have g := contDiff_inv (contDiff_gram X Y (b.smooth_at hy) (m := 0)
    (by norm_num)) (isUnit_iff_ne_zero.mpr (b.metric_det_pos hy).ne')
  have d (U : a.Form) := (U.cont i).continuousAt ((a.e i).open_source.mem_nhds hy)
  have c := continuousAt_trace_re (((g.continuousAt.mul (d H)).mul g.continuousAt).mul (d K))
  refine c.congr ?_
  filter_upwards [(a.e i).open_source.mem_nhds hy] with y h
  exact (H.contraction_chart K b h).symm

theorem contraction_nonneg (x : M) : 0 ≤ H.contraction H b x := by
  obtain ⟨ha, _, hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show (b.frame b x).g₀ 0 = 1 from (b.frame b x).base] at hg
  exact relativePair_nonneg ha hg (H.herm _ _ (a.point_mem x))

theorem contraction_sq_le (x : M) :
    H.contraction K b x ^ 2 ≤ H.contraction H b x * K.contraction K b x := by
  obtain ⟨ha, _, hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show (b.frame b x).g₀ 0 = 1 from (b.frame b x).base] at hg
  exact relativePair_sq_le ha hg (H.herm _ _ (a.point_mem x)) (K.herm _ _ (a.point_mem x))

end Form
end ComplexCover
end Kahler
