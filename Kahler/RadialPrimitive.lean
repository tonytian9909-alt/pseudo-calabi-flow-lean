module

public import Kahler.RadialDifferential
public import Kahler.RadialIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-! # A radial primitive of a closed Hermitian matrix field

On a convex coordinate neighbourhood the contraction of a (1,1) form
along straight segments gives a ∂̄-closed (0,1) form. The sum of its ∂
and the adjoint recovers the original matrix. Hermitian symmetry supplies
the conjugate closedness identity from the row identity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian Set MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : (ι → ℂ) → Matrix ι ι ℂ} {U : Set (ι → ℂ)} {z a : ι → ℂ} {t : ℝ}
local notation "W" => (ι → ℂ)

namespace Radial

def component (T : W → Matrix ι ι ℂ) (a : W) (j : ι) :=
  kernel a (fun k w => T w k j)

private theorem adjoint (op : IsOpen U) (herm : ∀ y ∈ U, (T y).IsHermitian)
    (hz : z ∈ U) (i j k : ι) (d : DifferentiableAt ℝ (fun y => T y i j) z) :
    conj (dz (X k) (Y k) (fun y => T y i j) z) =
      dbar (X k) (Y k) (fun y => T y j i) z := by
  rw [conj_dz _ _ d]
  exact dbar_congr _ _ ((op.eventually_mem hz).mono fun y hy => (herm y hy).apply j i)

variable (op : IsOpen U) (herm : ∀ z ∈ U, (T z).IsHermitian)
  (closed : ∀ z ∈ U, ∀ i j k, dz (X i) (Y i) (fun y => T y j k) z =
    dz (X j) (Y j) (fun y => T y i k) z)

include op herm closed in
theorem component_closed (hz : ray a z t ∈ U)
    (d : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) (ray a z t)) (i j : ι) :
    dbar (X i) (Y i) (fun w => component T a j w t) z =
      dbar (X j) (Y j) (fun w => component T a i w t) z := by
  unfold component
  rw [dbar_kernel i (fun k => d k j),dbar_kernel j (fun k => d k i)]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← adjoint op herm hz _ _ _ (d j k),← adjoint op herm hz _ _ _ (d i k),closed _ hz i j k]

include closed in
private theorem dz_component (hz : ray a z t ∈ U)
    (d : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) (ray a z t)) (i j : ι) :
    dz (X i) (Y i) (fun w => component T a j w t) z =
      (t : ℂ) * (T (ray a z t) i j +
        t * ∑ k, (z k - a k) * dz (X k) (Y k) (fun y => T y i j) (ray a z t)) := by
  unfold component
  rw [dz_kernel i (fun k => d k j)]
  congr 3
  exact Finset.sum_congr rfl fun k _ => congrArg _ (closed _ hz i k j)

include op herm closed in
/-- The second power of t accounts for the two degree-one slots of
the original form. This identity includes the centre t = 0. -/
theorem component_derivative (hz : ray a z t ∈ U)
    (d : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) (ray a z t)) (i j : ι) :
    HasDerivAt (fun r : ℝ => (r : ℂ)^2 * T (ray a z r) i j)
      (dz (X i) (Y i) (fun w => component T a j w t) z +
        conj (dz (X j) (Y j) (fun w => component T a i w t) z)) t := by
  have line : HasDerivAt (ray a z) (z-a) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (z-a)).const_add a
  have time : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have sq : HasDerivAt (fun r : ℝ => (r : ℂ)^2) (2 * (t : ℂ)) t := by
    simpa only [sq,two_mul,mul_one,one_mul] using! time.mul time
  refine (sq.mul ((d i j).hasFDerivAt.comp_hasDerivAt t line)).congr_deriv ?_
  rw [dz_component closed hz d i j, dz_component closed hz d j i,
    fderiv_wirtinger,Finset.sum_add_distrib]
  have he : conj (T (ray a z t) j i) = T (ray a z t) i j := (herm _ hz).apply i j
  simp only [map_mul,map_add,map_sum,Complex.conj_ofReal,he,Pi.sub_apply,
    fun k => adjoint op herm hz j i k (d j i),Function.comp_apply]
  ring

end Radial

open Radial in
theorem exists_radial_primitive (op : IsOpen U) (cv : Convex ℝ U)
    (reg : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) U)
    (herm : ∀ z ∈ U, (T z).IsHermitian)
    (closed : ∀ z ∈ U, ∀ i j k, dz (X i) (Y i) (fun y => T y j k) z =
      dz (X j) (Y j) (fun y => T y i k) z) {a : W} (ha : a ∈ U) :
    ∃ α : ι → W → ℂ, (∀ j, ContDiffOn ℝ ∞ (α j) U) ∧
      (∀ z ∈ U, ∀ i j, dbar (X i) (Y i) (α j) z = dbar (X j) (Y j) (α i) z) ∧
      (∀ z ∈ U, ∀ i j, dz (X i) (Y i) (α j) z +
        conj (dz (X j) (Y j) (α i) z) = T z i j) := by
  let K : Set ℝ := Icc 0 1
  have hk : IsCompact K := isCompact_Icc
  have smooth (j : ι) : ContDiffOn ℝ ∞ (Function.uncurry (component T a j)) (U ×ˢ K) :=
    kernel_smooth cv ha (fun k => reg k j)
  have first (j : ι) : ContDiffOn ℝ 1 (Function.uncurry (component T a j)) (U ×ˢ K) :=
    (smooth j).of_le (by simp)
  have diff (y : W) (hy : y ∈ U) (i j : ι) : DifferentiableAt ℝ (fun w => T w i j) y :=
    ((reg i j).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨fun j z => ∫ t in K, component T a j z t,?_,?_,?_⟩
  · exact fun j => ContDiffOn.parametric_integral op hk Subset.rfl (smooth j) hk.measure_lt_top.ne
  · intro z hz i j
    rw [(dbar_setIntegral _ _ (μ := volume) op hk (first j) hz).1,
      (dbar_setIntegral _ _ (μ := volume) op hk (first i) hz).1]
    refine setIntegral_congr_fun hk.measurableSet fun t ht => ?_
    have mem := ray_mem cv ha hz ht
    exact component_closed op herm closed mem (diff _ mem) i j
  · intro z hz i j
    obtain ⟨di,ci⟩ := dz_setIntegral (X i) (Y i) (μ := volume) op hk (first j) hz
    obtain ⟨dj,cj⟩ := dz_setIntegral (X j) (Y j) (μ := volume) op hk (first i) hz
    let G (t : ℝ) := dz (X i) (Y i) (fun w => component T a j w t) z +
      conj (dz (X j) (Y j) (fun w => component T a i w t) z)
    have cc : ContinuousOn (fun t => conj (dz (X j) (Y j) (fun w => component T a i w t) z)) K :=
      Complex.continuous_conj.comp_continuousOn cj
    have ic : IntervalIntegrable G volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact ci.add cc
    have deriv (t : ℝ) (ht : t ∈ uIcc 0 1) :
        HasDerivAt (fun r : ℝ => (r : ℂ)^2 * T (ray a z r) i j) (G t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have mem := ray_mem cv ha hz ht
      exact component_derivative op herm closed mem (diff _ mem) i j
    rw [di,dj,← integral_conj,← integral_add (ci.integrableOn_compact hk)
      (cc.integrableOn_compact hk)]
    change (∫ t in Icc (0 : ℝ) 1, G t) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt deriv ic]
    simp [ray]

end Kahler.ComplexCoordinates
