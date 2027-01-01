module

public import Kahler.PotentialCharts
public import Kahler.ComplexCoordinates
import Kahler.FrameContinuity
import Mathlib.Tactic.Ring

/-! # Green symmetry for complex Hessians on an open domain

For a Hermitian matrix density with divergence-free rows, the real
contractions of the two first derivatives cancel pointwise. Only one
test has to be supported in the domain. Applying this to the cofactor
of a Kähler pencil gives an identity at each value of the parameter.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus MeasureTheory Set Filter
open PotentialChart (complexify smooth_complexify)
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Operator Topology

namespace RealFlux

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {X Y : ι → E} {U : Set E} {C : E → Matrix ι ι ℂ} {x : E} {f h : E → ℝ}

/-- The real contraction against a Hermitian density is symmetric. -/
theorem pair_symm (X Y : ι → E) (herm : (C x).IsHermitian)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pair X Y C (complexify f) h x = pair X Y C (complexify h) f x := by
  have bar {u : E → ℝ} (hu : DifferentiableAt ℝ u x) (i : ι) :
      conj (dz (X i) (Y i) (complexify u) x) = dbar (X i) (Y i) (complexify u) x := by
    have d : DifferentiableAt ℝ (complexify u) x := Complex.ofRealCLM.differentiableAt.comp x hu
    rw [conj_dz _ _ d]
    simp [complexify]
  have anti (i j : ι) : conj (C x j i) = C x i j := herm.apply i j
  unfold pair coeff
  rw [← Complex.conj_re, map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change conj (dz (X i) (Y i) (complexify h) x *
    (C x j i * dbar (X j) (Y j) (complexify f) x)) =
    dz (X j) (Y j) (complexify f) x * (C x i j * dbar (X i) (Y i) (complexify h) x)
  rw [map_mul, map_mul, bar hh, anti, ← bar hf, starRingEnd_self_apply]
  ring

omit [NormedSpace ℝ E] in
private theorem outside {x : E} (hx : x ∉ tsupport h) :
    complexify h =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  simp [complexify, hz]

omit [Fintype ι] in
/-- Neither the real nor the complex derivatives are needed outside
the support of the compact factor. -/
theorem gram_zero_off_support (X Y : ι → E) (hx : x ∉ tsupport h) :
    gram X Y (complexify h) x = 0 := by
  rw [gram_congr X Y (outside hx)]
  have d (j) : dbar (X j) (Y j) (0 : E → ℂ) = 0 := by funext; simp [dbar]
  ext i j : 1
  simp [gram,metric,dz,d]

omit [Fintype ι] in
private theorem flux_zero (X Y : ι → E) (C : E → Matrix ι ι ℂ)
    (hx : x ∉ tsupport h) (k : Index ι) :
    components (coeff X Y C (complexify h)) k x = 0 := by
  simp [components,coeff,dbar,(outside hx).fderiv_eq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem integrable_trace (d : DensityOn X Y C U) (op : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hh : ContDiffOn ℝ 2 h U)
    {K : Set E} (hc : IsCompact K) (hs : K ⊆ U)
    (z : ∀ x ∉ K, h x = 0 ∨ gram X Y (complexify f) x = 0) :
    IntegrableOn (fun x => h x * (C x * gram X Y (complexify f) x).trace.re) U ν := by
  refine Integrable.integrableOn ((integrableOn_iff_integrable_of_support_subset
    (s := K) ?_).mp (ContinuousOn.integrableOn_compact hc ?_))
  · intro x hx
    by_contra out
    rcases z x out with l|r
    · exact hx (by simp [l])
    · exact hx (by simp [r])
  · intro x hx
    refine (hh.continuousOn.mono hs x hx).mul ?_
    have u := op.mem_nhds (hs hx)
    have cg := (contDiff_gram X Y ((smooth_complexify hf).contDiffAt u)
      (m := 0) (by norm_num)).continuousAt
    exact (continuousAt_trace_re ((d.smooth.contDiffAt u).continuousAt.mul cg)).continuousWithinAt

omit [FiniteDimensional ℝ E] in
/-- Integrability holds for both placements of the compactly supported
factor, without a global bound on the coefficients. -/
theorem DensityOn.integrable_hessian (d : DensityOn X Y C U)
    (op : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hh : ContDiffOn ℝ 2 h U)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ U) :
    IntegrableOn (fun x => h x * (C x * gram X Y (complexify f) x).trace.re) U ν ∧
    IntegrableOn (fun x => f x * (C x * gram X Y (complexify h) x).trace.re) U ν :=
  ⟨integrable_trace ν d op hf hh hc hs (fun _ o => Or.inl (image_eq_zero_of_notMem_tsupport o)),
   integrable_trace ν d op hh hf hc hs (fun _ o => Or.inr (gram_zero_off_support X Y o))⟩

/-- Move the complex Hessian from f to a test h. The flux whose
divergence integrates to zero is h times the flux of f minus f times
the flux of h. Both terms have support contained in that of h. -/
theorem DensityOn.integral_hessian_symm (d : DensityOn X Y C U)
    (op : IsOpen U) (herm : ∀ x ∈ U, (C x).IsHermitian)
    (hf : ContDiffOn ℝ 2 f U) (hh : ContDiffOn ℝ 2 h U)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ U) :
    (∫ x in U, h x * (C x * gram X Y (complexify f) x).trace.re ∂ν) =
      ∫ x in U, f x * (C x * gram X Y (complexify h) x).trace.re ∂ν := by
  let V (u : E → ℝ) := components (coeff X Y C (complexify u))
  let W (k : Index ι) := h * V f k - f * V h k
  have reg {u : E → ℝ} (sm : ContDiffOn ℝ 2 u U) (k : Index ι) :
      ContDiffOn ℝ 1 (V u k) U := by
    refine op.contDiffOn_iff.mpr fun x hx => ?_
    have nh := op.mem_nhds hx
    exact components_smooth_at (coeff_smooth_at X Y (d.smooth.contDiffAt nh)
      ((smooth_complexify sm).contDiffAt nh)) k
  have ws (k) : ContDiffOn ℝ 1 (W k) U :=
    ((hh.of_le one_le_two).mul (reg hf k)).sub ((hf.of_le one_le_two).mul (reg hh k))
  have sub (k) : tsupport (W k) ⊆ tsupport h := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra out
    have z : V h k x = 0 := flux_zero X Y C out k
    exact hx (by simp [W, z, image_eq_zero_of_notMem_tsupport out])
  have zero := Green.integral_div_open (ν := ν) op (dirs X Y) W ws
    (fun k => hc.of_isClosed_subset (isClosed_tsupport _) (sub k)) (fun k => (sub k).trans hs)
  obtain ⟨left,right⟩ := d.integrable_hessian ν op hf hh hc hs
  rw [← sub_eq_zero, ← integral_sub left right]
  refine Eq.trans ?_ zero
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  have nh := op.mem_nhds hx
  have df := (hf.contDiffAt nh).differentiableAt (by norm_num)
  have dh := (hh.contDiffAt nh).differentiableAt (by norm_num)
  have dv {u : E → ℝ} (sm : ContDiffOn ℝ 2 u U) (k) :=
    ((reg sm k).contDiffAt nh).differentiableAt one_ne_zero
  have deriv (k : Index ι) : fderiv ℝ (W k) x (dirs X Y k) =
      fderiv ℝ (h * V f k) x (dirs X Y k) - fderiv ℝ (f * V h k) x (dirs X Y k) := by
    unfold W
    rw [fderiv_sub (dh.mul (dv hf k)) (df.mul (dv hh k))]
    rfl
  simp only [deriv, Finset.sum_sub_distrib, V]
  rw [divergence_weighted_at X Y (d.smooth.contDiffAt nh) ((smooth_complexify hf).contDiffAt nh)
    (d.zero x hx) dh, divergence_weighted_at X Y (d.smooth.contDiffAt nh)
      ((smooth_complexify hh).contDiffAt nh) (d.zero x hx) df, pair_symm X Y (herm x hx) df dh]
  ring

end RealFlux

open ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℂ))
  [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)} {P f h : (ι → ℂ) → ℝ}
local notation "E" => (ι → ℂ)
local notation "G" => gram X Y (complexify P)

private theorem cofactor_test (u v : E → ℝ) {x : E} (pos : (G x).PosDef) :
    u x * (cofactor G x * gram X Y (complexify v) x).trace.re =
      u x * (G x).det.re * ((G x)⁻¹ * gram X Y (complexify v) x).trace.re := by
  rw [cofactor,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,← (Complex.pos_iff.mp pos.det_pos).2,zero_mul,sub_zero,mul_assoc]

/-- Both signed integrals in the local Green identity are finite. -/
theorem local_pencil_integrable (op : IsOpen U) (hp : ContDiffOn ℝ 3 P U)
    (pos : ∀ x ∈ U, (G x).PosDef) (hf : ContDiffOn ℝ 2 f U)
    (hh : ContDiffOn ℝ 2 h U) (hc : HasCompactSupport h) (hs : tsupport h ⊆ U) :
    IntegrableOn (fun x => h x * (G x).det.re * ((G x)⁻¹ * gram X Y (complexify f) x).trace.re) U ν ∧
    IntegrableOn (fun x => f x * (G x).det.re * ((G x)⁻¹ * gram X Y (complexify h) x).trace.re) U ν := by
  have d := RealFlux.DensityOn.of_cofactor X Y op (smooth_complexify hp)
    (fun x hx => (pos x hx).det_pos.ne'.isUnit)
  obtain ⟨left,right⟩ := d.integrable_hessian ν op hf hh hc hs
  exact ⟨left.congr_fun (fun x hx => cofactor_test h f (pos x hx)) op.measurableSet,
    right.congr_fun (fun x hx => cofactor_test f h (pos x hx)) op.measurableSet⟩

/-- Green symmetry in determinant units for any strictly PSH potential
on the open set. No global extension of the potential is required. -/
theorem local_pencil_green (op : IsOpen U) (hp : ContDiffOn ℝ 3 P U)
    (pos : ∀ x ∈ U, (G x).PosDef) (hf : ContDiffOn ℝ 2 f U)
    (hh : ContDiffOn ℝ 2 h U) (hc : HasCompactSupport h) (hs : tsupport h ⊆ U) :
    (∫ x in U, h x * (G x).det.re * ((G x)⁻¹ * gram X Y (complexify f) x).trace.re ∂ν) =
      ∫ x in U, f x * (G x).det.re * ((G x)⁻¹ * gram X Y (complexify h) x).trace.re ∂ν := by
  have d := RealFlux.DensityOn.of_cofactor X Y op (smooth_complexify hp)
    (fun x hx => (pos x hx).det_pos.ne'.isUnit)
  have real (x) (hx : x ∈ U) : (G x).det = ((G x).det.re : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.mp (pos x hx).det_pos).2.symm
  have herm (x) (hx : x ∈ U) : (cofactor G x).IsHermitian := by
    rw [cofactor,real x hx]
    exact (pos x hx).isHermitian.inv.smul (by simp [IsSelfAdjoint])
  refine Eq.trans ?_ ((d.integral_hessian_symm ν op herm hf hh hc hs).trans ?_)
  · exact setIntegral_congr_fun op.measurableSet fun x hx => (cofactor_test h f (pos x hx)).symm
  · exact setIntegral_congr_fun op.measurableSet fun x hx => cofactor_test f h (pos x hx)

end Kahler
