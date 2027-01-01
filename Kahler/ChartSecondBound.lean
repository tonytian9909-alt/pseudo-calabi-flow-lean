module

public import Kahler.Sobolev.SurfaceW22
public import Kahler.CoverTensor
public import Kahler.FrameInChart
import Kahler.HermitianPullEquiv
import Kahler.HolderSpaces.JetFamilyComp
import Kahler.RealChartBasis
import Kahler.ChartFirstBound
import Kahler.CoverResolvent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second derivatives on compact subsets of complex charts

The second derivative of the change from normal coordinates is determined
by the Christoffel symbol in the target chart. Bounds therefore require
no regularity of the choice of normal coordinates as the centre varies.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Set ComplexCoordinates ComplexHessian MatrixCalculus
open scoped Matrix.Norms.Operator Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)

private theorem norm_le_chart_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : W →L[ℝ] E) {C : ℝ} (hn : 0 ≤ C)
    (h : ∀ j, ‖L (realCoordinateBasis j)‖ ≤ C) :
    ‖L‖ ≤ (Fintype.card (ι × Fin 2) : ℝ) * C := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  conv_lhs => rw [← realCoordinateBasis.sum_repr v, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι × Fin 2, C * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (h j) (realCoordinateBasis_repr_le v j) (abs_nonneg _) hn
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

namespace ComplexCover.Potential
variable [DecidableEq ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) {i : κ} {y : ι → ℂ}

private theorem normal_metric_derivative (x : M) :
    fderiv ℝ (b.frame b x).g₀ 0 = 0 := by
  let L := fderiv ℝ (b.frame b x).g₀ 0
  have axes (k : ι) : L (X k) = 0 ∧ L (Y k) = 0 := by
    have h : (2:ℂ)⁻¹ • (L (X k) + (-Complex.I) • L (Y k)) = 0 := (b.frame b x).z_base k
    have t : (2:ℂ)⁻¹ • (L (X k) + Complex.I • L (Y k)) = 0 := (b.frame b x).bar_base k
    rw [smul_eq_zero, or_iff_right (by norm_num), neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [smul_eq_zero, or_iff_right (by norm_num), h, ← two_smul ℂ, smul_eq_zero,
      or_iff_right (by norm_num), smul_eq_zero, or_iff_right Complex.I_ne_zero] at t
    exact ⟨by rw [h, t, smul_zero], t⟩
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  rw [← realCoordinateBasis.sum_repr v, map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨k,j⟩ _
  rw [map_smul]
  fin_cases j <;> simp [realCoordinateBasis_real, realCoordinateBasis_imag,
    (axes k).1, (axes k).2]

/-- The four real blocks are counted in the sum with weight 1/4. The
two changes from coordinate maxima to operator norms each cost at most
the real dimension. -/
theorem normalHessian_opNorm_le (f : M → ℝ) (x : M) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ b.param b x)) 0‖ ≤
      (Fintype.card (ι × Fin 2) : ℝ) ^ 2 * 2 * Real.sqrt (b.normalHessianSq f x) := by
  let H := fderiv ℝ (fderiv ℝ (f ∘ b.param b x)) 0
  let T (i k : ι) := ((H (X k) (X i))^2 + (H (X k) (Y i))^2 +
    (H (Y k) (X i))^2 + (H (Y k) (Y i))^2) / 4
  have nn (i k : ι) : 0 ≤ T i k := by unfold T; positivity
  rw [sq, mul_assoc, mul_assoc]
  apply norm_le_chart_axes _ (by positivity)
  rintro ⟨k,l⟩
  apply norm_le_chart_axes _ (by positivity)
  rintro ⟨i,j⟩
  have h : T i k ≤ b.normalHessianSq f x :=
    (Finset.single_le_sum (f := T i) (fun m _ => nn i m) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, T i k)
        (fun m _ => Finset.sum_nonneg fun p _ => nn m p) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (b.normalHessianSq_nonneg _ _)]
  change (H (realCoordinateBasis (k,l)) (realCoordinateBasis (i,j)))^2 ≤ _
  unfold T at h
  fin_cases l <;> fin_cases j <;>
    simp [realCoordinateBasis_real, realCoordinateBasis_imag] <;>
    linarith only [h, sq_nonneg (H (X k) (X i)), sq_nonneg (H (X k) (Y i)),
      sq_nonneg (H (Y k) (X i)), sq_nonneg (H (Y k) (Y i))]

private theorem fromNormal_pull (hy : y ∈ (a.e i).source) :
    let g := b.fromNormal b (a.e i y) i
    ∀ᶠ p in 𝓝 0, ∀ v w, realMetricForm ((b.frame b (a.e i y)).g₀ p) v w =
      b.realChart i (g p) (fderiv ℝ g p v) (fderiv ℝ g p w) := by
  have hx := (a.e i).map_source hy
  filter_upwards [b.fromNormal_metrics b hx, (b.fromNormal_smooth b hx).eventually
    (by simp)] with p hp dp
  intro v w
  have d := dp.differentiableAt (by norm_num)
  rw [d.fderiv_restrictScalars ℝ]
  exact congrArg (fun r : ℂ => 2 * r.re) (pair_of_congruence d hp.2.2 v w)

private theorem fromNormal_estimate (hy : y ∈ (a.e i).source) (v : W) :
    ‖v‖ ≤ Real.sqrt ‖b.realChart i y‖ * ‖fderiv ℝ (b.fromNormal b (a.e i y) i) 0 v‖ := by
  let V := fderiv ℝ (b.fromNormal b (a.e i y) i) 0 v
  have h := (b.fromNormal_pull hy).self_of_nhds v v
  have one : (b.frame b (a.e i y)).g₀ 0 = 1 := (b.frame b (a.e i y)).base
  rw [b.fromNormal_at b hy, one, realMetricForm_apply, Matrix.one_mulVec] at h
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm] at h
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (norm_nonneg (b.realChart i y)), sq ‖V‖, ← mul_assoc]
  have e := (b.realChart i y).le_opNorm₂ V V
  apply le_trans _ e
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have m := Finset.single_le_sum (f := fun k => ‖v k‖^2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ j)
  rw [← h]
  linarith only [m, sq_nonneg ‖v j‖]

/-- Every chart velocity arises from a velocity in the normal chart. -/
theorem fromNormal_onto (hy : y ∈ (a.e i).source) :
    Function.Surjective (fderiv ℝ (b.fromNormal b (a.e i y) i) 0) := by
  let L := fderiv ℝ (b.fromNormal b (a.e i y) i) 0
  apply LinearMap.surjective_of_injective (f := L.toLinearMap)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h := b.fromNormal_estimate hy v
  change fderiv ℝ (b.fromNormal b (a.e i y) i) 0 v = 0 at hv
  rw [hv, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg v))

/-- In the normal frame the metric derivative vanishes at the centre.
Its Christoffel symbol vanishes there as well. -/
theorem fromNormal_second (hy : y ∈ (a.e i).source) (v w : W) :
    let g := b.fromNormal b (a.e i y) i
    fderiv ℝ (fderiv ℝ g) 0 v w =
      -christoffel (b.realChart i) y (fderiv ℝ g 0 v) (fderiv ℝ g 0 w) := by
  let x := a.e i y
  let g := b.fromNormal b x i
  let N := realMetricFormCLM ∘ (b.frame b x).g₀
  have hg : g 0 = y := b.fromNormal_at b hy
  have hx := (a.e i).map_source hy
  have sm : ContDiffAt ℝ 2 g 0 :=
    ((b.fromNormal_smooth b hx).restrict_scalars ℝ).of_le (by norm_num)
  have m : IsMetricAt N 0 := by
    have e : N 0 = realMetricForm (1 : Matrix ι ι ℂ) :=
      congrArg realMetricForm (b.frame b x).base
    unfold IsMetricAt
    rw [e]
    exact ⟨realMetricForm_symm Matrix.isHermitian_one, realMetricForm_pos Matrix.PosDef.one⟩
  have d : DifferentiableAt ℝ (b.frame b x).g₀ 0 :=
    (b.frame b x).smooth_g₀.differentiableAt (by norm_num)
  have dc : DifferentiableAt ℝ realMetricFormCLM ((b.frame b x).g₀ 0) :=
    ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := Matrix ι ι ℂ)
      (F := W →L[ℝ] W →L[ℝ] ℝ) realMetricFormCLM
  have zero : christoffel N 0 v w = 0 := by
    have dn : fderiv ℝ N 0 = 0 := by
      rw [show N = realMetricFormCLM ∘ (b.frame b x).g₀ from rfl,
        fderiv_comp 0 dc d, b.normal_metric_derivative]
      simp
    apply m.eq_of_pair
    intro z
    rw [christoffel_pair m.2, dn]
    simp
  have c : DifferentiableAt ℝ (b.realChart i) (g 0) := by
    rw [hg]
    exact (b.contDiffAt_realMetric hy).differentiableAt (by norm_num)
  have mc : IsMetricAt (b.realChart i) (g 0) := hg.symm ▸ b.realChart_metric hy
  have j := christoffel_pullback sm (B := N) (dc.comp 0 d)
    c (b.fromNormal_pull hy) m mc (b.fromNormal_onto hy) v w
  rw [zero, map_zero, hg] at j
  exact eq_neg_of_add_eq_zero_left j.symm

/-- The chart second derivative is the covariant Hessian plus the
differential applied to the chart Christoffel symbol. -/
theorem chart_second_eq (hy : y ∈ (a.e i).source) {f : M → ℝ}
    (hf : ContDiffAt ℝ 2 (f ∘ a.e i) y) (v w : W) :
    let g := b.fromNormal b (a.e i y) i
    let V := fderiv ℝ g 0 v
    let U := fderiv ℝ g 0 w
    fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y V U =
      fderiv ℝ (fderiv ℝ (f ∘ b.param b (a.e i y))) 0 v w +
      fderiv ℝ (f ∘ a.e i) y (christoffel (b.realChart i) y V U) := by
  let g := b.fromNormal b (a.e i y) i
  let F := f ∘ a.e i
  have hx := (a.e i).map_source hy
  have hg : g 0 = y := b.fromNormal_at b hy
  have sm : ContDiffAt ℝ 2 g 0 :=
    ((b.fromNormal_smooth b hx).restrict_scalars ℝ).of_le (by norm_num)
  have germ : F ∘ g =ᶠ[𝓝 0] f ∘ b.param b (a.e i y) :=
    (b.fromNormal_local b hx).mono fun _ e => congrArg f e
  have eq := Little.second_comp (f := F) (by rwa [hg]) sm
  rw [germ.fderiv.fderiv_eq, hg] at eq
  have h : fderiv ℝ (fderiv ℝ (f ∘ b.param b (a.e i y))) 0 v w =
      fderiv ℝ F y (fderiv ℝ (fderiv ℝ g) 0 v w) +
      fderiv ℝ (fderiv ℝ F) y (fderiv ℝ g 0 v) (fderiv ℝ g 0 w) :=
    congrArg (fun L : W →L[ℝ] W →L[ℝ] ℝ => L v w) eq
  rw [b.fromNormal_second hy, map_neg] at h
  dsimp only
  rw [h, add_comm, ← add_assoc, add_neg_cancel, zero_add]

/-- Quantitative comparison in operator norm before taking bounds on a compact set. -/
theorem chart_second_norm_le (hy : y ∈ (a.e i).source) {f : M → ℝ}
    (hf : ContDiffAt ℝ 2 (f ∘ a.e i) y) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ (f ∘ b.param b (a.e i y))) 0‖ * ‖b.realChart i y‖ +
      ‖fderiv ℝ (f ∘ a.e i) y‖ * ‖christoffel (b.realChart i) y‖ := by
  let H := fderiv ℝ (fderiv ℝ (f ∘ b.param b (a.e i y))) 0
  let L := fderiv ℝ (f ∘ a.e i) y
  let B := b.realChart i y
  let A := christoffel (b.realChart i) y
  let g := b.fromNormal b (a.e i y) i
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro V U
  obtain ⟨v,rfl⟩ := b.fromNormal_onto hy V
  obtain ⟨w,rfl⟩ := b.fromNormal_onto hy U
  rw [b.chart_second_eq hy hf, add_mul, add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine (H.le_opNorm₂ v w).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (b.fromNormal_estimate hy v)
      (norm_nonneg H)) (b.fromNormal_estimate hy w) (norm_nonneg _) (by positivity)).trans ?_
    have e : (Real.sqrt ‖B‖)^2 = ‖B‖ := Real.sq_sqrt (norm_nonneg B)
    change ‖H‖ * (Real.sqrt ‖B‖ * ‖fderiv ℝ g 0 v‖) *
        (Real.sqrt ‖B‖ * ‖fderiv ℝ g 0 w‖) ≤ ‖H‖ * ‖B‖ * ‖fderiv ℝ g 0 v‖ * ‖fderiv ℝ g 0 w‖
    conv_rhs => rw [← e]
    exact le_of_eq (by ring)
  · refine (L.le_opNorm _).trans ?_
    rw [mul_assoc ‖L‖, mul_assoc ‖L‖]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm₂ _ _) (norm_nonneg _)

/-- One constant works for every real function twice differentiable with
continuous derivatives in the given chart at the evaluation point. -/
theorem chart_second_bound_at (i : κ) {D : Set W} (hd : IsCompact D)
    (sub : D ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ) (y : W), y ∈ D →
      ContDiffAt ℝ 2 (f ∘ a.e i) y →
      ‖fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y‖ ^ 2 ≤
        C * (b.normalHessianSq f (a.e i y) + b.gradEnergy f (a.e i y)) := by
  have d (y : W) (hy : y ∈ D) : ContDiffAt ℝ 2 (b.realChart i) y :=
    b.contDiffAt_realMetric (sub hy)
  obtain ⟨B,hB⟩ := hd.exists_bound_of_continuousOn (f := b.realChart i)
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
  obtain ⟨A,hA⟩ := hd.exists_bound_of_continuousOn (f := christoffel (b.realChart i))
    (fun y hy => (contDiffAt_christoffel (n := 1) (b.realChart_metric (sub hy)).2
      ((d y hy).of_le (by norm_num))).continuousAt.continuousWithinAt)
  obtain ⟨K,hK,hg⟩ := b.chart_fderiv_le_length i hd sub
  let N := (Fintype.card (ι × Fin 2) : ℝ)^2 * 2
  refine ⟨(N * |B| + K * |A|)^2, sq_nonneg _, fun f y hy hf => ?_⟩
  let S := b.normalHessianSq f (a.e i y) + b.gradEnergy f (a.e i y)
  have nh := b.normalHessianSq_nonneg f (a.e i y)
  have ng := b.gradEnergy_nonneg f (a.e i y)
  have hs : 0 ≤ S := add_nonneg nh ng
  have n : 0 ≤ N := by unfold N; positivity
  have H := (b.normalHessian_opNorm_le f (a.e i y)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right ng)) n)
  have L : b.length f (a.e i y) ≤ Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    rw [b.length_energy]
    exact le_add_of_nonneg_left nh
  have G := (hg f y hy (hf.differentiableAt (by norm_num))).trans
    (mul_le_mul_of_nonneg_left L hK)
  have q := (b.chart_second_norm_le (sub hy) hf).trans (add_le_add
    (mul_le_mul H ((hB y hy).trans (le_abs_self B)) (norm_nonneg (b.realChart i y)) (by positivity))
    (mul_le_mul G ((hA y hy).trans (le_abs_self A))
      (norm_nonneg (christoffel (b.realChart i) y)) (by positivity)))
  change _ ≤ N * Real.sqrt S * |B| + K * Real.sqrt S * |A| at q
  rw [mul_right_comm N, mul_right_comm K, ← add_mul] at q
  have p := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y)) q 2
  rw [mul_pow, Real.sq_sqrt hs] at p
  exact p

/-- The comparison for the test space of the Lichnerowicz energy. -/
theorem chart_second_bound (i : κ) {D : Set W} (hd : IsCompact D)
    (sub : D ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : a.Test4, ∀ y ∈ D,
      ‖fderiv ℝ (fderiv ℝ (z.val ∘ a.e i)) y‖ ^ 2 ≤
        C * (b.normalHessianSq z.val (a.e i y) + b.gradEnergy z.val (a.e i y)) := by
  obtain ⟨C,hC,h⟩ := b.chart_second_bound_at i hd sub
  exact ⟨C,hC,fun z y hy => h z.val y hy
    ((Test4.twice z i).contDiffAt ((a.e i).open_source.mem_nhds (sub hy)))⟩

end ComplexCover.Potential
end Kahler
