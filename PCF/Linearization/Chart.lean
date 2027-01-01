module

public import PCF.Linearization.Matrix
public import Kahler.CoverSegment
public import Kahler.CoverLaplacian
public import Kahler.CoverRicci
import Mathlib.Tactic.NormNum

/-! # Coordinate realization of the linearization

Use affine lines to differentiate the metric and the velocity. The
direction needs two spatial derivatives only. The elliptic variation
is proved separately for differentiable pressure Hessians, including
the case of a jointly smooth family.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler MatrixCalculus ComplexHessian Filter
open PotentialChart (complexify)
open scoped Matrix.Norms.Operator Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u v : E → ℝ} (A B : ι → E)

def line (u v : E → ℝ) (s : ℝ) (x : E) := u x + s * v x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem line_deriv (u v : E → ℝ) (x : E) :
    HasDerivAt (fun s => line u v s x) (v x) 0 := by
  simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add (u x))

theorem line_gram_deriv (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun s => gram A B (complexify (line u v s)) x)
      (gram A B (complexify v) x) 0 := by
  have e (s : ℝ) : gram A B (complexify (line u v s)) x =
      gram A B (complexify u) x + s • gram A B (complexify v) x := by
    simpa only [line, one_mul, one_smul] using!
      gram_real_linear A B 1 s (contDiff_ofReal hu) (contDiff_ofReal hv)
  simp_rw [e]
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const
    (gram A B (complexify v) x)).const_add (gram A B (complexify u) x))

variable [DecidableEq ι] {R : Matrix ι ι ℂ} {m c q t : ℝ}
  {P : ℝ → E → ℝ} {Q : E → ℝ}

/-- First variation of the residual and of the initial-value map,
on the line φ + sv. Here f is the value of φ at the given spatial point
as a function of time, and u is the local metric potential at time t. -/
theorem linearize_residual {f z : ℝ → ℝ} (df : DifferentiableAt ℝ f t)
    (dz : DifferentiableAt ℝ z t) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hp : HasDerivAt (fun s => P s x) (-q) 0)
    (hg : (gram A B (complexify u) x).det ∈ Complex.slitPlane) :
    HasDerivAt (fun s => (deriv (line f z s) t -
      ((Complex.log (gram A B (complexify (line u v s)) x).det).re - c) + P s x,
      line f z s 0))
      (deriv z t - relativeReal (gram A B (complexify u) x) (gram A B (complexify v) x) - q,
       z 0) 0 := by
  have h : HasDerivAt (fun s => deriv (line f z s) t) (deriv z t) 0 := by
    have e (s : ℝ) : deriv (line f z s) t = deriv f t + s * deriv z t :=
      (df.hasDerivAt.add (dz.hasDerivAt.const_mul _)).deriv
    simp_rw [e]
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (deriv z t)).const_add (deriv f t))
  have e : line u v 0 = u := by ext; simp [line]
  have d := residual_deriv (c := c) h (line_gram_deriv A B hu hv) hp (by rwa [e])
  rw [e] at d
  exact d.prodMk (line_deriv f z 0)

/-- Differentiate in the parameter and commute both spatial derivatives.
The pressure solver itself is not assumed linear. -/
theorem linearize_pressure (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hg : IsUnit (gram A B (complexify u) x).det)
    (hp : ContDiffAt ℝ 3 (Function.uncurry P) (0,x))
    (dq : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => P s y) (-Q y) 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), IsPressure (gram A B (complexify (line u v s)) x)
      (gram A B (complexify (P s)) x) R m) :
    IsVariation (gram A B (complexify u) x) (gram A B (complexify (P 0)) x) R
      (gram A B (complexify v) x) (gram A B (complexify Q) x) := by
  have e : line u v 0 = u := by ext; simp [line]
  have d : HasDerivAt (fun s => gram A B (complexify (P s)) x)
      (-gram A B (complexify Q) x) 0 := by
    have neg : gram A B (-complexify Q) x = -gram A B (complexify Q) x := by
      have dh : ContDiffAt ℝ 2 (-Q) x :=
        contDiffAt_velocity hp (by norm_num) dq
      have hq : ContDiffAt ℝ 2 Q x := by simpa only [Pi.neg_apply, neg_neg] using dh.neg
      have eq : -complexify Q = complexify (fun y => (-1) * Q y + 0 * Q y) := by
        ext y; simp [complexify]
      rw [eq, gram_real_linear A B _ _ (contDiff_ofReal hq) (contDiff_ofReal hq),
        zero_smul, add_zero, neg_one_smul]
    rw [← neg]
    refine hasDerivAt_gram (u := fun s => complexify (P s)) A B (contDiff_ofReal hp) ?_
    filter_upwards [dq] with y hy
    simpa only [complexify, Pi.neg_apply, Complex.ofRealCLM_apply, Complex.ofReal_neg] using!
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hy
  have eq := IsPressure.variation he (line_gram_deriv A B hu hv) d (by rwa [e])
  rwa [e] at eq

end PCF.ParabolicTheory
