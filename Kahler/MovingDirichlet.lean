module

public import Kahler.MovingLaplacian
public import Kahler.Energy.CoverAubinGreen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first variation of a Dirichlet integral in a fixed Kähler class

The test and the potential may have different velocities. The result
uses the time derivative of the moving Laplacian of the test. Green
symmetry eliminates the time derivative of the test itself.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set MatrixCalculus MeasureTheory TimeIntegral
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {I : Set ℝ} {t : ℝ} {b : a.Potential} {g : ℝ → a.Potential}
  {φ f : ℝ → M → ℝ} {v : M → ℝ}
  (op : IsOpen I) (rep : ∀ s ∈ I, b.Represents (g s) (φ s))
  (reg : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => (g p.1).v i p.2)
    (I ×ˢ (a.e i).source))
  (ht : t ∈ I)
  (dg : ∀ i y, y ∈ (a.e i).source →
    HasDerivAt (fun s => (g s).metric i y) (a.hessian v i y) t)
include w op rep reg ht dg

theorem moving_integral_deriv
    (test : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (ι → ℂ) => f p.1 (a.e i p.2))
      (I ×ˢ (a.e i).source)) :
    HasDerivAt (fun s => ∫ x, f s x ∂(g s).probability ν)
      (∫ x, speed f t x + f t x * (g t).laplacian v x ∂(g t).probability ν) t := by
  let F := fun s => b.ratio (g s)
  have log (i : κ) := (b.joint_ratio g op reg i).of_le one_le_two
  have fam : Family (b.probability ν) (fun s => (g s).probability ν) f F I :=
    ⟨fun s hs => (rep s hs).probability_ratio w ν,
     a.time_continuousOn (fun i => (test i).continuousOn),
     a.time_continuousOn (fun i => (log i).continuousOn)⟩
  have mov := Moving.of_cover a fam (by rw [op.interior_eq]; exact test)
    (by rw [op.interior_eq]; exact log)
  have hi : t ∈ interior I := op.interior_eq.symm ▸ ht
  have rate : speed F t = (g t).laplacian v := ratio_speed b dg
  rw [← rate, integral_add (g := fun x => f t x * speed F t x)
    ((slice mov.velocity hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((slice fam.values ht).mul (slice mov.variation hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simpa only [moment, TimeIntegral.rate, Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    using mov.moment_deriv (p := 1) le_rfl hi

theorem moving_dirichlet_deriv
    (test : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => f p.1 (a.e i p.2))
      (I ×ˢ (a.e i).source)) :
    let q := fun s => (g s).laplacian (f s)
    HasDerivAt (fun s => (g s).dirichlet ν (f s))
      (-(∫ x, 2 * f t x * speed q t x + f t x * (g t).hessianPair v (f t) x +
        f t x * q t x * (g t).laplacian v x ∂(g t).probability ν)) t := by
  intro q
  let h := fun s x => f s x * q s x
  have slices (s : ℝ) (hs : s ∈ I) : a.Twice (f s) := fun i =>
    ((test i).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨hs,hy⟩)
  have hj (i : κ) : ContDiffOn ℝ 1 (fun p : ℝ × (ι → ℂ) => h p.1 (a.e i p.2))
      (I ×ˢ (a.e i).source) :=
    ((test i).of_le (by norm_num)).mul ((joint_moving_laplacian op reg test i).of_le one_le_two)
  have deriv := (moving_integral_deriv w ν op rep reg ht dg (f := h) hj).neg
  have eq : (fun s => (g s).dirichlet ν (f s)) =ᶠ[𝓝 t]
      (fun s => -(∫ x, h s x ∂(g s).probability ν)) := by
    filter_upwards [op.mem_nhds ht] with s hs
    exact ((g s).pairing_self w ν (slices s hs)).symm
  have hv := slices t ht
  have hd := twice_speed op test ht
  let μ := (g t).probability ν
  let A := fun x => speed f t x * q t x
  let B := fun x => f t x * (g t).laplacian (speed f t) x
  let C := fun x => speed h t x + h t x * (g t).laplacian v x
  have green : (∫ x, A x ∂μ) = ∫ x, B x ∂μ :=
    neg_injective ((g t).pairing_comm w ν hd hv)
  have hi : t ∈ interior I := op.interior_eq.symm ▸ ht
  have cont := a.time_regular (I := I) (φ := h) (by rw [op.interior_eq]; exact hj)
  have df := a.time_regular (I := I) (φ := f) (by
    rw [op.interior_eq]; exact fun i => (test i).of_le (by norm_num))
  have log := a.time_regular (I := I) (φ := fun s => b.ratio (g s)) (by
    rw [op.interior_eq]; exact fun i => (b.joint_ratio g op reg i).of_le one_le_two)
  have cv : Continuous ((g t).laplacian v) := (ratio_speed b dg) ▸ slice log.2.1 hi
  have int {p : M → ℝ} (hp : Continuous p) : Integrable p μ :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia : Integrable A μ := int ((a.continuous_test hd).mul ((g t).continuous_laplacian hv))
  have ib : Integrable B μ := int ((a.continuous_test hv).mul ((g t).continuous_laplacian hd))
  have ic : Integrable C μ := int ((slice cont.2.1 hi).add ((slice cont.1 hi).mul cv))
  have swap : (∫ x, C x - A x + B x ∂μ) = ∫ x, C x ∂μ := by
    rw [integral_add (ic.sub' ia) ib, integral_sub ic ia, green, sub_add_cancel]
  have point (x : M) : 2 * f t x * speed q t x + f t x * (g t).hessianPair v (f t) x +
      f t x * q t x * (g t).laplacian v x = C x - A x + B x := by
    have dq := moving_laplacian_deriv op test ht dg x
    have dq' : speed q t x = _ := dq.deriv
    have dh : speed h t x = _ := ((df.2.2 t hi x).hasDerivAt.mul dq).deriv
    unfold C A B
    rw [dh,dq']
    unfold h q speed
    ring
  simp_rw [point]
  rw [swap]
  exact deriv.congr_of_eventuallyEq eq

end Kahler.ComplexCover.Potential
