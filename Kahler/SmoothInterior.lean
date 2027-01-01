module

public import Kahler.InteriorTransfer

/-! # Classical smooth interior regularity in real coordinates

The sole external input concerns Euclidean balls. We transport the
equation and the quadratic ellipticity bound to each ball separately,
so the original coefficients only need to be elliptic on compact sets.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Metric
open scoped ContDiff Topology

/-- Smooth case of Gilbarg–Trudinger, Theorem 6.17. We only need a
constant zeroth-order coefficient and zero drift. No boundary data or
sign condition on the constant enters this interior assertion. -/
def GilbargTrudingerSmooth (d : ℕ) : Prop :=
  0 < d → ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
    let D := ball z r
    ∀ a, InteriorMatrix D a →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) D) →
    ∀ (c : ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiffOn ℝ ∞ f D → ContDiffOn ℝ 2 u D →
    (∀ x ∈ D, matrixOperator (a x) (fderiv ℝ (fderiv ℝ u) x) = c * u x - f x) →
    ContDiffOn ℝ ∞ u D

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "R" => EuclideanSpace ℝ (Fin d)

/-- Interior regularity for a Hessian contraction in arbitrary linear
coordinates. Ellipticity constants may depend on the compact set. -/
theorem GilbargTrudingerSmooth.of_equiv (ref : GilbargTrudingerSmooth d)
    (hd : 0 < d) (e : R ≃L[ℝ] E) {U : Set E} (op : IsOpen U)
    {A : E → Hess E →L[ℝ] ℝ} (sm : ContDiffOn ℝ ∞ A U)
    (ell : ∀ K, IsCompact K → K ⊆ U → ∃ l : ℝ, 0 < l ∧
      ∀ x ∈ K, ∀ ξ : E →L[ℝ] ℝ, l * ‖ξ‖^2 ≤ A x (ξ.smulRight ξ))
    {c : ℝ} {u : E → ℝ} (reg : ContDiffOn ℝ 2 u U)
    (rhs : ContDiffOn ℝ ∞ (fun y => c * u y - A y (fderiv ℝ (fderiv ℝ u) y)) U) :
    ContDiffOn ℝ ∞ u U := by
  intro x hx
  let z := e.symm x
  have hz : z ∈ e ⁻¹' U := by simpa [z] using hx
  obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp
    ((op.preimage e.continuous).mem_nhds hz)
  let D := ball z r
  have compact : IsCompact (closure D) := (isCompact_closedBall z r).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  have map : MapsTo e (closure D) U := fun _ hy => inside (closure_ball_subset_closedBall hy)
  obtain ⟨l,hl,lower⟩ := ell (e '' closure D) (compact.image e.continuous)
    (image_subset_iff.mpr map)
  obtain ⟨k,hk,lower'⟩ := transform_lower e hl lower
  have ts : ContDiffOn ℝ ∞ (transform e A) (closure D) :=
    (sm.comp e.contDiff.contDiffOn map).clm_comp contDiffOn_const
  have mat := interiorMatrix_of_symbol compact ts.continuousOn hk
    (fun y hy => lower' y (mem_image_of_mem _ hy))
  have entries (i j) : ContDiffOn ℝ ∞ (fun y => matrixCoeff (transform e A y) i j) D :=
    (((ts.clm_apply contDiffOn_const).add
      (ts.clm_apply contDiffOn_const)).div_const _).mono subset_closure
  have mapD : MapsTo e D U := fun _ h => map (subset_closure h)
  have solve := ref hd z r hr _ mat entries c _ _ (rhs.comp e.contDiff.contDiffOn mapD)
    (reg.comp e.contDiff.contDiffOn mapD) (fun y hy => by
      rw [matrixOperator_transform e A (reg.contDiffAt (op.mem_nhds (mapD hy)))]
      simp only [Function.comp_apply, sub_sub_cancel])
  have res : ContDiffAt ℝ ∞ ((u ∘ e) ∘ e.symm) x :=
    (solve.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr : z ∈ D))).comp x
      e.symm.contDiff.contDiffAt
  have eq : (u ∘ e) ∘ e.symm = u := by ext; simp
  rw [eq] at res
  exact res.contDiffWithinAt

end Kahler.Schauder
