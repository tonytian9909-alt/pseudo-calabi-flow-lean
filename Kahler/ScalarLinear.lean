module

public import Kahler.AtlasScalar
public import Kahler.GramLinear

/-! # Linear combinations of scalar tests in a fixed atlas -/
@[expose] public section
noncomputable section
open Kahler ComplexHessian ScalarHessian RealFlux MeasureTheory Measure Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

variable {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Kahler.RealFlux.TestChange
open Matrix

private theorem hol_linear (X Y : ι → E) {x : E} {u v : E → ℂ} (a b : ℂ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    grad X Y (fun z => a*u z+b*v z) x = a • grad X Y u x + b • grad X Y v x :=
  funext (grad_linear X Y a b (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num)))

private theorem anti_linear (X Y : ι → E) {x : E} {u v : E → ℂ} (a b : ℂ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    (fun i => dbar (X i) (Y i) (fun z => a*u z+b*v z) x) =
      a • (fun i => dbar (X i) (Y i) u x) + b • (fun i => dbar (X i) (Y i) v x) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dbar_eq]
  exact dir_linear _ _ _ a b (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num))

theorem linear [Fintype ι] {X Y : ι → E} {X' Y' : ι → V} {u v : E → ℂ} {u' v' : V → ℂ}
    {x : E} {y : V} {A : Matrix ι ι ℂ}
    (tu : TestChange A X Y u u x X' Y' u' u' y)
    (tv : TestChange A X Y v v x X' Y' v' v' y)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hu' : ContDiffAt ℝ 2 u' y) (hv' : ContDiffAt ℝ 2 v' y) (a b : ℂ) :
    TestChange A X Y (fun z => a*u z+b*v z) (fun z => a*u z+b*v z) x
      X' Y' (fun z => a*u' z+b*v' z) (fun z => a*u' z+b*v' z) y := by
  constructor
  · rw [gram_linear X' Y' a b hu' hv', gram_linear X Y a b hu hv, tu.hessian, tv.hessian,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
  · rw [hol_linear X' Y' a b hu' hv', hol_linear X Y a b hu hv, tu.du, tv.du,
      mulVec_add, mulVec_smul, mulVec_smul]
  · rw [anti_linear X' Y' a b hu' hv', anti_linear X Y a b hu hv, tu.df, tv.df,
      mulVec_add, mulVec_smul, mulVec_smul]

end Kahler.RealFlux.TestChange

open Kahler.PotentialChart
variable [Fintype ι] [DecidableEq ι] {X κ : Type*} [Fintype κ] [MeasurableSpace X] [TopologicalSpace X]
  [MeasurableSpace V] {ω : Measure V}
  {s : X → NormalPair ι E}
  {f g : X → ℝ} {F G : X → E → ℂ}

/-- A single scalar atlas is closed under the affine tests used below. -/
theorem Kahler.PotentialAtlas.Scalar.linear {μ : Measure X} {A : PotentialAtlas κ μ ω s}
    (hf : A.Scalar f F) (hg : A.Scalar g G)
    (df : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x) (dg : ∀ x, ContDiffAt ℝ 2 (G x) (s x).x)
    (r t : ℝ) : A.Scalar (fun x => r*f x+t*g x)
      (fun x z => (r:ℂ)*F x z+(t:ℂ)*G x z) := by
  constructor
  · intro i
    exact (contDiffOn_const.mul (hf.smooth i)).add (contDiffOn_const.mul (hg.smooth i))
  · intro i y hy
    let c := A.chart i
    have h := (hf.change i y hy).linear (hg.change i y hy) (df (c.param y)) (dg (c.param y))
      ((smooth_complexify (hf.smooth i)).contDiffAt (c.isOpen.mem_nhds hy))
      ((smooth_complexify (hg.smooth i)).contDiffAt (c.isOpen.mem_nhds hy)) r t
    have eq : c.pull (fun x => r*f x+t*g x) =
        (fun z => (r:ℂ)*c.pull f z+(t:ℂ)*c.pull g z) := by
      funext z
      simp [PotentialChart.pull, complexify]
    dsimp only
    rw [show (A.chart i).pull _ = _ from eq]
    exact h
