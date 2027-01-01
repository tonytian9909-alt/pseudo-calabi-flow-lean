module

public import Kahler.Energy.FutakiVariation
public import Kahler.SmoothPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Invariance of the Futaki pairing along an affine Kähler segment

The real field acts on functions by Z. Its local scalar action and
the integration by parts rule are the only field identities used here.
No derivative of a family of automorphisms is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter ComplexHessian ComplexCoordinates
open PotentialChart (smooth_complexify)
open scoped Topology Matrix.Norms.Operator ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}

/-- Differentiation on any smooth reparametrization of the affine segment.
The parameter need only take values in the closed unit interval. -/
theorem Represents.segment_metric_deriv (rep : b.Represents u φ)
    {p : ℝ → ℝ} (inside : ∀ s, p s ∈ Icc (0 : ℝ) 1) {s r : ℝ}
    (d : HasDerivAt p r s) (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    HasDerivAt (fun z => (b.segment u (p z)).metric i y) (a.hessian (r • φ) i y) s := by
  have smooth := (smooth_complexify (rep.smooth i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)
  have hf := smooth.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  have scale : a.hessian (r • φ) i y = r • (u.metric i y - b.metric i y) := by
    simpa only [zero_mul, add_zero, zero_smul, rep.gram hy] using!
      gram_real_linear X Y r 0 hf hf
  simp_rw [b.segment_metric u (inside _) hy, scale]
  exact (d.smul_const _).const_add _

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {Z : (M → ℝ) → M → ℝ}

/-- Infinitesimal scalar equivariance and the integrated product rule
with div Z = Δθ. The shift c is spatially constant. -/
structure LiePotential (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (Z : (M → ℝ) → M → ℝ) (θ : a.Test4) : Prop where
  scalar : ∀ x, b.scalarVariation θ x = Z b.scalarCurvature x
  divergence : ∀ f g, a.Twice f → a.Twice g → ∀ c : ℝ,
    (∫ x, Z f x * (g x - c) +
      f x * (Z g x + (g x - c) * b.laplacian θ.val x) ∂b.probability ν) = 0

theorem LiePotential.integral_zero {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {θ : a.Test4} (lie : b.LiePotential ν Z θ) (hs : a.Twice b.scalarCurvature)
    (v : a.Test4) (r c : ℝ) :
    (∫ x, r * Z v.val x * (b.scalarCurvature x - c) +
      (r • v).val x * b.scalarMeasureVariation c θ x ∂b.probability ν) = 0 := by
  have h := lie.divergence _ _ (Test4.twice v) hs c
  have zero := congrArg (fun z => r * z) h
  rw [← integral_const_mul, mul_zero] at zero
  refine Eq.trans ?_ zero
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change r * Z v.val x * (b.scalarCurvature x - c) +
    r * v.val x * b.scalarMeasureVariation c θ x = _
  rw [scalarMeasureVariation, lie.scalar]
  ring

variable [CompactSpace M] [Nonempty M]

include w in
/-- The velocity is rφ at the time under consideration. The same r
multiplies the field action on φ. -/
theorem LiePotential.futaki_deriv_zero {I : Set ℝ} {g : ℝ → a.Potential} {t : ℝ}
    {θ : ℝ → a.Test4} (lie : (g t).LiePotential ν Z (θ t))
    (op : IsOpen I) (reg : ∀ i, ContDiffOn ℝ 6
      (fun p : ℝ × (ι → ℂ) => (g p.1).v i p.2) (I ×ˢ (a.e i).source))
    {ψ : ℝ → M → ℝ} (rep : ∀ s ∈ I, b.Represents (g s) (ψ s)) (ht : t ∈ I)
    (v : a.Test4) (r : ℝ) (dg : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => (g s).metric i y) (a.hessian (r • v.val) i y) t)
    (cd : Continuous (Z v.val))
    (test : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (ι → ℂ) => (θ p.1).val (a.e i p.2))
      (I ×ˢ (a.e i).source))
    (dθ : ∀ x, HasDerivAt (fun s => (θ s).val x) (r * Z v.val x) t) (c : ℝ) :
    HasDerivAt (fun s => (g s).futaki ν c (θ s)) 0 t := by
  have d := futaki_deriv (θ := θ) (δ := fun x => r * Z v.val x)
    op reg w ν rep ht (r • v) dg (continuous_const.mul cd) test dθ c
  have hs : a.Twice (g t).scalarCurvature := by
    intro i
    have slice : ContDiffOn ℝ 2 (fun y : ι → ℂ => (t,y)) (a.e i).source :=
      contDiffOn_const.prodMk contDiffOn_id
    have r := (joint_scalarCurvature (g := g) op reg i).comp slice (fun _ hy => ⟨ht,hy⟩)
    simpa only [Function.comp_def] using r
  exact d.congr_deriv (lie.integral_zero hs v r c)

include w in
/-- Reparametrize the closed segment by sin². This makes both endpoints
interior parameter values and uses no extension through nonpositive metrics. -/
theorem Represents.futaki_eq (rep : b.Represents u φ) (hb : b.Smooth) (hu : u.Smooth)
    (θ δ : a.Test4) (dθ : δ.val = Z φ)
    (lie : ∀ t ∈ Icc (0 : ℝ) 1, (b.segment u t).LiePotential ν Z (θ + t • δ))
    (c : ℝ) :
    u.futaki ν c (θ + δ) = b.futaki ν c θ := by
  let p (s : ℝ) := Real.sin s ^ 2
  have inside (s : ℝ) : p s ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (Real.sin_sq_add_cos_sq s)⟩
  have cp : ContDiff ℝ 6 p := Real.contDiff_sin.pow 2
  let g (s : ℝ) := b.segment u (p s)
  let f (s : ℝ) := θ + p s • δ
  have reg (i : κ) : ContDiffOn ℝ 6 (fun q : ℝ × (ι → ℂ) => (g q.1).v i q.2)
      (univ ×ˢ (a.e i).source) := by
    have left := ((hb i).of_le (show (6 : WithTop ℕ∞) ≤ ∞ by simp)).comp
      (contDiffOn_snd (s := (univ : Set ℝ) ×ˢ (a.e i).source)) (fun _ hz => hz.2)
    have right := ((hu i).of_le (show (6 : WithTop ℕ∞) ≤ ∞ by simp)).comp
      (contDiffOn_snd (s := (univ : Set ℝ) ×ˢ (a.e i).source)) (fun _ hz => hz.2)
    have p' := cp.comp_contDiffOn
      (contDiffOn_fst (s := (univ : Set ℝ) ×ˢ (a.e i).source))
    refine (((contDiffOn_const (c := 1)).sub p').mul left).add (p'.mul right) |>.congr ?_
    intro q _
    exact congrFun (b.segment_v u (inside q.1) i) q.2
  have test (i : κ) : ContDiffOn ℝ 1 (fun q : ℝ × (ι → ℂ) => (f q.1).val (a.e i q.2))
      (univ ×ˢ (a.e i).source) := by
    have z (v : a.Test4) : ContDiffOn ℝ 1 (fun q : ℝ × (ι → ℂ) => v.val (a.e i q.2))
        (univ ×ˢ (a.e i).source) :=
      ((v.property i).of_le (by norm_num)).comp contDiffOn_snd (fun _ h => h.2)
    exact (z θ).add (((cp.of_le (by norm_num)).comp_contDiffOn contDiffOn_fst).mul (z δ))
  have cd : Continuous (Z φ) := dθ ▸ a.continuous_test (Test4.twice δ)
  have d (s : ℝ) : HasDerivAt (fun t => (g t).futaki ν c (f t)) 0 s := by
    have ds := (cp.differentiable (by norm_num) s).hasDerivAt
    refine LiePotential.futaki_deriv_zero w ν (θ := f) (g := g) (t := s)
      (lie _ (inside s)) isOpen_univ reg (ψ := fun t => p t • φ)
      (fun t _ => rep.segment (inside t)) (mem_univ _)
      ⟨φ,rep.smooth⟩ _ (rep.segment_metric_deriv inside ds) cd test ?_ c
    intro x
    change HasDerivAt (fun t => θ.val x + p t * δ.val x) (deriv p s * Z φ x) s
    rw [← dθ]
    exact (ds.mul_const _).const_add _
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) (Real.pi / 2) 0
  simpa only [g,f,p,Real.sin_pi_div_two,Real.sin_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
    segment_zero,segment_one,zero_smul,one_smul,add_zero] using eq

end Kahler.ComplexCover.Potential
