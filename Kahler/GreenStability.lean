module

public import Kahler.GreenOperator
public import Kahler.SegmentComparison
import Kahler.SegmentOperator
import Kahler.SymmetricNorm
import Kahler.ReverseSegment
public import Kahler.Energy.CoverAubinCocycleSegment
import Mathlib.Tactic.Positivity

/-! # Lipschitz stability on the whole mean-zero Hilbert space

Take the two variational inequalities in opposite directions on the same
segment. Density and the self-adjoint norm formula preserve the coefficient
of the quadratic bound, including when the bound is zero.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {ψ φ : X → ℝ} {B L : ℝ} (w : a.Partition)

local notation "H" => (centeredL2 (b.probability ν))

variable {G R : ↥(centeredL2 (b.probability ν)) →L[ℝ] ↥(centeredL2 (b.probability ν))}

include w in
theorem Represents.green_quadratic (rep : b.Represents k ψ) (solve : b.PoissonTests k ν)
    (hg : b.IsGreen k ν G) {F : H} (h : a.Test4)
    (zero : (∫ x, h.val x ∂b.probability ν) = 0)
    (ae : F.val =ᵐ[b.probability ν] h.val) :
    k.DualBound ν (b.probability ν) h.val ⟪F, G F⟫ ∧
    ∃ y : a.Test, ⟪F, G F⟫ = (∫ x, h.val x * y.val x ∂b.probability ν) ∧
      ⟪F, G F⟫ = k.dirichlet ν y.val := by
  obtain ⟨y, sol⟩ := solve h zero
  have act : G F = b.centeredTest ν y :=
    (congrArg G (rep.centeredOperator_eq w y sol ae).symm).trans (rep.green_apply w solve hg y)
  have eq : ⟪F, G F⟫ = ∫ x, h.val x * y.val x ∂b.probability ν := by
    rw [act]
    change ⟪F, centerL2 (b.probability ν) (b.testL2 ν y)⟫ = _
    rw [inner_centerL2, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae, b.testL2_ae ν y] with x hx hy
    rw [Real.inner_apply, hx, hy]
  obtain ⟨energy, dual⟩ := rep.poisson_dual (ν := ν) w y.property sol
  exact ⟨eq.symm ▸ dual, y, eq, eq.trans energy⟩

include w in
theorem GreenComparison.quadratic_le (comp : k.GreenComparison u ν (b.probability ν) L)
    (rk : b.Represents k ψ) (ru : b.Represents u φ)
    (sk : b.PoissonTests k ν) (su : b.PoissonTests u ν)
    (hg : b.IsGreen k ν G) (hr : b.IsGreen u ν R)
    (f : a.Test4) :
    let F := a.centeredTestL2 (b.probability ν) f
    ⟪F, R F⟫ ≤ ⟪F, G F⟫ + L * ‖F‖ ^ 2 := by
  intro F
  obtain ⟨h, zero, ae⟩ := a.centeredTestL2_rep (b.probability ν) f
  have d := (rk.green_quadratic w sk hg h zero ae).1
  obtain ⟨_, y, opt, energy⟩ := ru.green_quadratic w su hr h zero ae
  have cmp := comp h.val (a.continuous_test4 h) zero _ d y.val y.property
  rw [← opt, ← energy, ← norm_sq_centeredL2 _ ae] at cmp
  rw [two_mul] at cmp
  exact le_of_add_le_add_left cmp

include w in
theorem GreenComparison.norm_sub_le (up : k.GreenComparison u ν (b.probability ν) L)
    (lo : u.GreenComparison k ν (b.probability ν) L) (hl : 0 ≤ L)
    (rk : b.Represents k ψ) (ru : b.Represents u φ)
    (sk : b.PoissonTests k ν) (su : b.PoissonTests u ν)
    (hg : b.IsGreen k ν G) (hr : b.IsGreen u ν R) :
    ‖R - G‖ ≤ L := by
  have adj : IsSelfAdjoint (R - G) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (ru.green_selfAdjoint w su hr),
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (rk.green_selfAdjoint w sk hg)]
  apply opNorm_le_of_dense_quadratic _ adj (a.denseRange_centeredTestL2 (b.probability ν)) hl
  intro f
  let F := a.centeredTestL2 (b.probability ν) f
  change |⟪F, R F - G F⟫| ≤ _
  rw [inner_sub_right, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (up.quadratic_le w rk ru sk su hg hr f),
    sub_le_iff_le_add'.mpr (lo.quadratic_le w ru rk su sk hr hg f)⟩

/-- Construct both inverses on the same Hilbert space. The common segment
bound used in the construction does not enter the stability estimate. -/
theorem Represents.green_stability (rk : b.Represents k ψ) (ru : k.Represents u φ)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (solve : ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (k.segment u t) ν)
    (lowK : ∀ x, -B ≤ b.ratio k x) (lowU : ∀ x, -B ≤ b.ratio u x)
    (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L) :
    ∃ G R : H →L[ℝ] H, b.IsGreen k ν G ∧ b.IsGreen u ν R ∧
      IsSelfAdjoint G ∧ IsSelfAdjoint R ∧ ‖R - G‖ ≤ 2 * Real.exp B * L := by
  have first := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have last := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have sk : b.PoissonTests k ν := by simpa using solve 0 first
  have su : b.PoissonTests u ν := by simpa using solve 1 last
  have rb := rk.symm.diff ru
  obtain ⟨K, bound⟩ := b.bounded_segment_ratio k u
  obtain ⟨_, _, build⟩ := uniform_green w pi K
  obtain ⟨G, hg, _⟩ := build _ _ rk sk (by simpa using bound 0 first)
  obtain ⟨R, hr, _⟩ := build _ _ rb su (by simpa using bound 1 last)
  have up := rk.green_comparison w ru pi solve lowK lowU cap hl
  have lo := rb.green_comparison w ru.symm pi (reverse_poisson solve) lowU lowK
    (by simpa only [Pi.neg_apply, abs_neg] using cap) hl
  exact ⟨G, R, hg, hr, rk.green_selfAdjoint w sk hg, rb.green_selfAdjoint w su hr,
    up.norm_sub_le w lo (by positivity) rk rb sk su hg hr⟩

/-- Tian–Zheng, Lemma 2.1 (2.2a), with the actual sup norm of the
difference of the two given representatives. No upper density enters
the final constant. -/
theorem Represents.green_lipschitz (rk : b.Represents k ψ) (ru : b.Represents u φ)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (solve : ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (k.segment u t) ν)
    {l : ℝ} (hl : 0 < l)
    (lowK : ∀ x, l ≤ Real.exp (b.ratio k x)) (lowU : ∀ x, l ≤ Real.exp (b.ratio u x)) :
    let v : C(X, ℝ) := ⟨φ - ψ, a.continuous_test (rk.diff ru).twice⟩
    ∃ G R : H →L[ℝ] H, b.IsGreen k ν G ∧ b.IsGreen u ν R ∧
      IsSelfAdjoint G ∧ IsSelfAdjoint R ∧ ‖R - G‖ ≤ 2 * l⁻¹ * ‖v‖ := by
  intro v
  have log_bound {r : ℝ} (h : l ≤ Real.exp r) : -(-Real.log l) ≤ r := by
    rw [neg_neg, Real.log_le_iff_le_exp hl]
    exact h
  have bound := rk.green_stability w (rk.diff ru) pi solve
    (fun x => log_bound (lowK x)) (fun x => log_bound (lowU x))
    (fun x => v.norm_coe_le_norm x) (norm_nonneg v)
  rwa [Real.exp_neg, Real.exp_log hl] at bound

end Kahler.ComplexCover.Potential
