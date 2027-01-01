module

public import Kahler.LinearizedSymmetry
public import Kahler.Energy.CoverAubinGreen
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum

/-! # Variation of the normalized Dirichlet form

Along an affine Kähler segment the total volume stays fixed. The first
variation of Green's formula therefore brings in the mixed Hessian
expression with the same probability normalization. Interchanging the
three tests puts the undifferentiated potential difference in front,
as needed in the energy comparison underlying Tian–Zheng (2.2a).
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k u : a.Potential} {φ : X → ℝ}

theorem hessianPair_comm (g : a.Potential) (f v : X → ℝ) (x : X) :
    g.hessianPair f v x = g.hessianPair v f x :=
  MatrixCalculus.relativePair_comm _ _ _

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- Move one of the Hessians to the outer test by differentiating Green's
symmetry in the direction of the other Hessian. -/
theorem integral_mixed_symm (g : a.Potential) (w : a.Partition) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] (f v p : a.Test4) :
    (∫ x, f.val x * (g.laplacian p.val x * g.laplacian v.val x -
      g.hessianPair p.val v.val x) ∂g.volume ν) =
    ∫ x, p.val x * (g.laplacian f.val x * g.laplacian v.val x -
      g.hessianPair f.val v.val x) ∂g.volume ν := by
  have eq : (∫ x, f.val x * (g.laplacian v.val x * g.laplacian p.val x -
      g.hessianPair v.val p.val x) ∂g.volume ν) =
      ∫ x, p.val x * (g.laplacian v.val x * g.laplacian f.val x -
        g.hessianPair v.val f.val x) ∂g.volume ν :=
    g.integral_lapPair_symm w ν (Form.hess_local v.property) f p
  simpa only [mul_comm (g.laplacian v.val _), g.hessianPair_comm v.val] using eq

/-- The polarized variation needs C⁴ regularity of the two tests and
the metric potentials. No spatial derivative of a curvature tensor enters. -/
theorem Represents.pairing_deriv (h : k.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (f v : a.Test4) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let g := k.segment u t
    HasDerivAt (fun r => (k.segment u r).pairing ν f.val v.val)
      (-(∫ x, φ x * (g.laplacian f.val x * g.laplacian v.val x -
        g.hessianPair f.val v.val x) ∂g.probability ν)) t := by
  let g := k.segment u t
  let p : a.Test4 := ⟨φ,h.smooth⟩
  let path (s : ℝ) := k.segment u (t+s)
  let I := (fun s : ℝ => t+s) ⁻¹' Ioo 0 1
  have ho : IsOpen I := isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have hz : 0 ∈ I := by simpa [I] using ht
  have base : path 0 = g := by simp [path,g]
  have affine (s : ℝ) (hs : s ∈ I) (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
      (path s).metric i y = g.metric i y + s • (Form.testHess p).coeff i y := by
    have e : (Form.testHess p).coeff i y = u.metric i y - k.metric i y := h.gram hy
    unfold path g
    rw [e,k.segment_metric u (Ioo_subset_Icc_self (show t+s ∈ Ioo 0 1 from hs)) hy,
      k.segment_metric u (Ioo_subset_Icc_self ht) hy,add_smul,add_assoc]
  have d : HasDerivAt (fun s => ∫ x, f.val x * (path s).laplacian v.val x ∂(path s).volume ν)
      (∫ x, f.val x * (g.laplacian p.val x * g.laplacian v.val x -
        g.hessianPair p.val v.val x) ∂g.volume ν) (t-t) := by
    rw [sub_self]
    have d := g.lapPair_deriv ν (u := path) (T := Form.testHess p) f v
      (Form.hess_local p.property) ho hz base affine
    exact d
  rw [g.integral_mixed_symm w ν f v p] at d
  have mass (r : ℝ) : (k.segment u r).volume ν univ = k.volume ν univ := by
    by_cases hr : r ∈ Icc 0 1
    · exact ((h.segment hr).mass w ν).symm
    · rw [k.segment_of_notMem u hr]
  simpa only [pairing, probability, integral_smul_measure, smul_eq_mul, mass,
    path, add_sub_cancel, g, p] using!
      ((d.comp_sub_const t t).const_mul ((k.volume ν univ)⁻¹).toReal).neg

/-- In particular, the sign is negative for the convention
E(v) = -∫ v Δv. -/
theorem Represents.dirichlet_deriv (h : k.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (v : a.Test4) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let g := k.segment u t
    HasDerivAt (fun r => (k.segment u r).dirichlet ν v.val)
      (-(∫ x, φ x * ((g.laplacian v.val x)^2 - g.hessianPair v.val v.val x)
        ∂g.probability ν)) t := by
  have hv : a.Twice v.val := fun i => (v.property i).of_le (by norm_num)
  simpa only [pairing_self _ w ν hv,sq] using h.pairing_deriv w ν v v ht

end Kahler.ComplexCover.Potential
