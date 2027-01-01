module

public import Kahler.LinearizedForm
public import Kahler.LinearizedGreen
import Mathlib.Tactic.NormNum

/-! # A mixed Hessian identity on compact complex covers

Differentiate ∫ Δ_{b+s∂∂̄f} h dV_{b+s∂∂̄f} = 0 using a fixed reference
volume and a genuine two-sided variation. The variation of the volume
gives the product of the two Laplacians. The inverse metric gives minus
the contraction of the complex Hessians.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Set TimeIntegral ComplexCoordinates ComplexHessian MatrixCalculus MeasureTheory
open PotentialChart (smooth_complexify)
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f h : M → ℝ}

/-- Contract two Hermitian Hessians in a common chart. -/
def hessianPair (f h : M → ℝ) (x : M) : ℝ :=
  relativePair (b.metric (a.index x) (a.point x))
    (a.hessian f (a.index x) (a.point x)) (a.hessian h (a.index x) (a.point x))

def lapDensity (u : ℝ → a.Potential) (h : M → ℝ) (s : ℝ) (x : M) :=
  Real.exp (b.ratio (u s) x) * (u s).laplacian h x

def formTrace (T : a.Form) (x : M) :=
  relativeReal (b.metric (a.index x) (a.point x)) (T.coeff (a.index x) (a.point x))

def formPair (T : a.Form) (h : M → ℝ) (x : M) :=
  relativePair (b.metric (a.index x) (a.point x)) (T.coeff (a.index x) (a.point x))
    (a.hessian h (a.index x) (a.point x))

variable {T : a.Form} {u : ℝ → a.Potential} {I : Set ℝ}
  (hm : ∀ s ∈ I, ∀ i y, y ∈ (a.e i).source →
      (u s).metric i y = b.metric i y + s • T.coeff i y)
include hm

theorem lapDensity_smooth
    (ht : T.LocallyHessian)
    (hh : ∀ i, ContDiffOn ℝ 3 (h ∘ a.e i) (a.e i).source) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y => b.lapDensity u h s (a.e i y))
      (I ×ˢ (a.e i).source) := by
  let G (p : ℝ × (ι → ℂ)) := b.metric i p.2
  let H (k : M → ℝ) (p : ℝ × (ι → ℂ)) := a.hessian k i p.2
  let A (p : ℝ × (ι → ℂ)) := G p + p.1 • T.coeff i p.2
  suffices d : ContDiffOn ℝ 1 (fun p => (A p).det.re / (G p).det.re *
      relativeReal (A p) (H h p)) (I ×ˢ (a.e i).source) by
    refine d.congr fun p hp => ?_
    rw [Function.uncurry_apply_pair, lapDensity, b.exp_ratio _ hp.2,
      (u _).laplacian_chart (fun j => (hh j).of_le (by norm_num)) hp.2,
      chartLap, hm p.1 hp.1 i _ hp.2]
    rfl
  intro p hp
  have hg : ContDiffAt ℝ 1 G p :=
    (contDiff_gram X Y (b.smooth_at hp.2) (m := 1) (by norm_num)).comp p contDiffAt_snd
  obtain ⟨v,hv,he⟩ := ht
  have dt : ContDiffAt ℝ 1 (T.coeff i) p.2 := by
    apply (contDiff_gram X Y ((smooth_complexify (hv i)).contDiffAt
      ((a.e i).open_source.mem_nhds hp.2)) (m := 1) (by norm_num)).congr_of_eventuallyEq
    filter_upwards [(a.e i).open_source.mem_nhds hp.2] with y hy using he i y hy
  have ht (k : M → ℝ) (hk : ContDiffOn ℝ 3 (k ∘ a.e i) (a.e i).source) :
      ContDiffAt ℝ 1 (H k) p :=
    (contDiff_gram X Y ((smooth_complexify hk).contDiffAt ((a.e i).open_source.mem_nhds hp.2))
      (m := 1) (by norm_num)).comp p contDiffAt_snd
  have ha : ContDiffAt ℝ 1 A p := hg.add (contDiffAt_fst.smul (dt.comp p contDiffAt_snd))
  have unit : IsUnit (A p).det := by
    have eq : A p = (u p.1).metric i p.2 := (hm p.1 hp.1 i _ hp.2).symm
    rw [eq]
    exact isUnit_iff_ne_zero.mpr ((u p.1).metric_det_pos hp.2).ne'
  have hc := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp p
    ((contDiff_inv ha unit).mul (ht h (hh i)))
  exact (((Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_det ha)).div
    (Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_det hg))
    (b.density_pos i _ hp.2).ne').mul
      (Complex.reCLM.contDiff.contDiffAt.comp p hc)).contDiffWithinAt

theorem lapDensity_deriv (hi : I ∈ 𝓝 (0 : ℝ)) (hu : u 0 = b) (x : M) :
    HasDerivAt (fun s => b.lapDensity u h s x)
      (b.formTrace T x * b.laplacian h x - b.formPair T h x) 0 := by
  let i := a.index x
  let y := a.point x
  let G (s) := (u s).metric i y
  let D := T.coeff i y
  let E := a.hessian h i y
  have dg : HasDerivAt G D 0 := by
    have d : HasDerivAt (fun s : ℝ => b.metric i y + s • D) D 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add (b.metric i y)
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [hi] with r hr using hm r hr i y (a.point_mem x)
  have unit : (G 0).det ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (Complex.pos_iff.mp ((u 0).metric_det_pos (a.point_mem x))).1)
  have dr := ((real_log_det_deriv dg unit).sub_const
    (Complex.log (b.metric i y).det).re).exp
  have dl := relativeReal_deriv dg (hasDerivAt_const 0 E)
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero unit))
  have d := dr.mul dl
  have e : G 0 = b.metric i y := by simp only [G,hu]
  have z : relativeReal (b.metric i y) 0 = 0 := by simp [relativeReal]
  rw [e, z, sub_self, Real.exp_zero, one_mul, one_mul, zero_sub, ← sub_eq_add_neg] at d
  simp only [lapDensity, ratio, logDet, Complex.sub_re]
  exact d

omit hm
variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

/-- Polarized form of the complex Hessian L² identity. -/
theorem integral_hessianPair
    (hf : ∀ i, ContDiffOn ℝ 4 (f ∘ a.e i) (a.e i).source)
    (hh : ∀ i, ContDiffOn ℝ 3 (h ∘ a.e i) (a.e i).source) :
    (∫ x, b.hessianPair f h x ∂b.volume ν) =
      ∫ x, b.laplacian f x * b.laplacian h x ∂b.volume ν := by
  let := b.volume_finite ν
  obtain ⟨I,ho,h₀,u,hu,hm⟩ := b.form_path (Form.hess_local hf)
  let g := b.lapDensity u h
  have hi := ho.mem_nhds h₀
  have ht : (0:ℝ) ∈ interior I := mem_interior_iff_mem_nhds.mpr hi
  have cg := a.time_regular (I := I) (φ := g)
    (fun i => (b.lapDensity_smooth hm (Form.hess_local hf) hh i).mono
      (prod_mono interior_subset Subset.rfl))
  have cg' := cg.1
  rw [ho.interior_eq] at cg'
  have de := integral_deriv (ν := b.volume ν) cg' cg.2.1
    (fun s hs x => (cg.2.2 s hs x).hasDerivAt) ht
  have he : (fun s => ∫ x, g s x ∂b.volume ν) =ᶠ[𝓝 0] (fun _ => 0) := by
    refine Eventually.of_forall fun s => ?_
    have hz := (u s).integral_laplacian w ν (fun i => (hh i).of_le (by norm_num))
    rw [b.volume_ratio ν (u s), integral_exp_density (b.continuous_ratio _)] at hz
    exact hz
  have z := de.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  have eq (x : M) : b.hessianPair f h x =
      b.laplacian f x * b.laplacian h x - speed g 0 x := by
    have d : speed g 0 x = b.laplacian f x * b.laplacian h x - b.hessianPair f h x :=
      (b.lapDensity_deriv (h := h) hm hi hu x).deriv
    rw [d, sub_sub_cancel]
  have k : Continuous (fun x => b.laplacian f x * b.laplacian h x) :=
    (b.continuous_laplacian (fun i => (hf i).of_le (by norm_num))).mul
      (b.continuous_laplacian (fun i => (hh i).of_le (by norm_num)))
  simp_rw [eq]
  rw [integral_sub (k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((slice cg.2.1 ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    z, sub_zero]

/-- The smooth test identity behind the p = 2 case of Chen–Zheng Lemma 5.11. -/
theorem integral_hessian_sq (hf : ∀ i, ContDiffOn ℝ 4 (f ∘ a.e i) (a.e i).source) :
    (∫ x, b.hessianPair f f x ∂b.volume ν) = ∫ x, (b.laplacian f x)^2 ∂b.volume ν := by
  simpa only [sq] using b.integral_hessianPair w ν hf (fun i => (hf i).of_le (by norm_num))

end Kahler.ComplexCover.Potential
