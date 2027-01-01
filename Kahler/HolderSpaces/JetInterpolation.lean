module

public import Kahler.ChartDerivativePair
public import Kahler.ChartBiLip
import Kahler.HolderSpaces.UnitBallDerivativeBound
import Kahler.HolderSpaces.LittleHolderCompact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! # Compactness from the product of the uniform and strong norms

On each closed coordinate ball the Hessian is bounded by a multiple
of the strong norm. The Landau estimate then bounds the first derivative
using only the product of norms. Compactness makes the resulting local
Lipschitz estimates uniform over the whole space.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter
open scoped Topology

section Ball
variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem derivative_rescale (f : W → Y) (z : W) (r : ℝ) :
    fderiv ℝ (fun p => f (z + r • p)) = r • fun p => fderiv ℝ f (z + r • p) := by
  funext p
  rw [Pi.smul_apply, fderiv_comp_smul (f := fun y => f (z + y)) r, fderiv_comp_add_left]

/-- Rescale a coordinate ball of radius at most one. The Hessian of the
rescaled function acquires a factor r², which is at most one. -/
theorem ball_landau {f : W → Y} {z : W} {r A H : ℝ} (hr : 0 < r) (le : r ≤ 1)
    (reg : ContDiffOn ℝ 2 f (ball z r)) (ha : 0 ≤ A) (ah : A ≤ H)
    (val : ∀ x ∈ ball z r, ‖f x‖ ≤ A)
    (hess : ∀ x ∈ ball z r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H)
    (x : W) (hx : x ∈ ball z r) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt (36 * (A * H)) / r := by
  let g (p : W) := f (z + r • p)
  have maps : MapsTo (fun p => z + r • p) (ball (0 : W) 1) (ball z r) := by
    intro p hp
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hp)
  have cg : ContDiffOn ℝ 2 g (ball 0 1) :=
    reg.comp (contDiffOn_const.add (contDiffOn_id.const_smul r)) maps
  have hd (p) (hp : p ∈ ball (0 : W) 1) : ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ H := by
    unfold g
    rw [derivative_rescale, fderiv_const_smul_field, derivative_rescale,
      Pi.smul_apply, Pi.smul_apply, smul_smul]
    let D := fderiv ℝ (fderiv ℝ f) (z + r • p)
    apply (ContinuousLinearMap.opNorm_smul_le (r * r) D).trans
    rw [Real.norm_of_nonneg (mul_nonneg hr.le hr.le)]
    exact (mul_le_of_le_one_left (norm_nonneg D)
      ((mul_le_of_le_one_left hr.le le).trans le)).trans (hess _ (maps hp))
  let p := r⁻¹ • (x - z)
  have hp : p ∈ ball (0 : W) 1 := by
    rw [mem_ball_zero_iff, show p = r⁻¹ • (x - z) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_lt_iff₀ hr, mul_one, ← dist_eq_norm]
    exact hx
  have e : z + r • p = x := by rw [show p = r⁻¹ • (x - z) from rfl, smul_inv_smul₀ hr.ne',
    add_sub_cancel]
  have bound := unitBall_landau cg ha ah (fun _ h => val _ (maps h)) hd p hp
  unfold g at bound
  rw [derivative_rescale, Pi.smul_apply, e, norm_smul, Real.norm_of_nonneg hr.le] at bound
  rw [le_div_iff₀ hr, mul_comm]
  exact Real.le_sqrt_of_sq_le bound

end Ball

section Compact
variable {X V : Type*} [MetricSpace X] [CompactSpace X]

private theorem common_lipschitz {f : V → X → ℝ} {M : ℝ} (val : ∀ v x, ‖f v x‖ ≤ M)
    (diag : ∀ x : X, ∃ C : ℝ, ∀ᶠ q : X × X in 𝓝 (x,x), ∀ v,
      ‖f v q.1 - f v q.2‖ ≤ C * dist q.1 q.2) :
    ∃ C : ℝ, ∀ v x y, ‖f v x - f v y‖ ≤ C * dist x y := by
  have near (x y : X) : ∃ C : ℝ, ∀ᶠ q : X × X in 𝓝 (x,y), ∀ v,
      ‖f v q.1 - f v q.2‖ ≤ C * dist q.1 q.2 := by
    by_cases h : x = y
    · subst y
      exact diag x
    obtain ⟨C,hC⟩ := exists_gt ((M + M) / dist x y)
    have ct : Continuous (fun q : X × X => C * dist q.1 q.2) :=
      continuous_const.mul (continuous_fst.dist continuous_snd)
    refine ⟨C, ?_⟩
    filter_upwards [ct.continuousAt.eventually
      (lt_mem_nhds ((div_lt_iff₀ (dist_pos.mpr h)).mp hC))] with q hq v
    exact (norm_sub_le _ _).trans ((add_le_add (val v _) (val v _)).trans hq.le)
  have all : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (univ : Set (X × X)), ∀ v,
      ‖f v z.2.1 - f v z.2.2‖ ≤ z.1 * dist z.2.1 z.2.2 := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ _
    obtain ⟨C,h⟩ := near x y
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually h]
      with z hz hq v
    exact (hq v).trans (mul_le_mul_of_nonneg_right hz dist_nonneg)
  obtain ⟨C,hC⟩ := all.curry.exists
  exact ⟨C,fun v x y => hC.self_of_nhdsSet (x,y) (mem_univ _) v⟩

end Compact

namespace ComplexCover.Coordinates
open Little

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) (lip : ∀ i, ChartBiLip (a.e i))
  (S : F →L[ℝ] C(X,ℝ)) (ev : ∀ f x, S f x = r.ev x f)
local notation "W" => (I → ℂ)

private theorem field_bound {D A : Type*} [MetricSpace D] [CompactSpace D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {β : ℝ} (T : E →L[ℝ] Space β D A) :
    ∃ L : ℝ, ∀ v : E, ∀ y : D, ‖Little.ev y (T v)‖ ≤ L * ‖v‖ :=
  ⟨‖T‖,fun v y => (Little.norm_ev_le (T v) y).trans (T.le_opNorm v)⟩

include c in
theorem second_bound {i : κ} {D : Set W} [CompactSpace ↥D] (src : D ⊆ (a.e i).source) :
    ∃ L : ℝ, ∀ v : E, ∀ y ∈ D,
      ‖fderiv ℝ (fderiv ℝ (fun p => r.ev (a.e i p) (ι v))) y‖ ≤ L * ‖v‖ := by
  obtain ⟨T,eval⟩ := c.derivativePair src
  obtain ⟨L,hL⟩ := field_bound T
  refine ⟨L,fun v y hy => ?_⟩
  have b := hL v ⟨y,hy⟩
  rw [eval, Prod.norm_def] at b
  exact (le_max_right _ _).trans b

include c lip ev

private theorem local_product (B : ℝ) (x : X) :
    ∃ C : ℝ, ∀ᶠ q : X × X in 𝓝 (x,x), ∀ v : E, ‖S (ι v)‖ * ‖v‖ ≤ B →
      ‖r.ev q.1 (ι v) - r.ev q.2 (ι v)‖ ≤ C * dist q.1 q.2 := by
  let i := a.index x
  let e := a.e i
  let z := e.symm x
  have tgt : x ∈ e.target := a.mem x
  obtain ⟨R,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_source.mem_nhds (e.map_target tgt))
  let ρ := min R 1
  have pos : 0 < ρ := lt_min hr zero_lt_one
  have sm : ρ ≤ 1 := min_le_right _ _
  have src : closedBall z ρ ⊆ (a.e i).source :=
    (closedBall_subset_closedBall (min_le_left R 1)).trans sub
  obtain ⟨C,second⟩ := c.second_bound src
  let L := max ‖S.comp ι‖ C
  let K := Real.sqrt (36 * (L * B)) / ρ
  have kn : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) pos.le
  obtain ⟨M,U,hU,hu⟩ := (lip i).2 _ tgt
  have near : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ e.target ∧ e.symm y ∈ ball z ρ :=
    (eventually_mem_set.mpr hU).and ((e.open_target.eventually_mem tgt).and
      ((e.continuousAt_symm tgt).eventually (ball_mem_nhds z pos)))
  refine ⟨K * M, ?_⟩
  filter_upwards [continuousAt_fst.eventually near, continuousAt_snd.eventually near]
    with q h₁ h₂ v hv
  let f (p : W) := r.ev (e p) (ι v)
  have reg : ContDiffOn ℝ 2 f (ball z ρ) :=
    (c.regular v i).mono (ball_subset_closedBall.trans src)
  have cap (y : W) (_ : y ∈ ball z ρ) : ‖f y‖ ≤ ‖S (ι v)‖ :=
    (congrArg norm (ev (ι v) (e y)).symm).le.trans ((S (ι v)).norm_coe_le_norm _)
  have high (y : W) (hy : y ∈ ball z ρ) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ L * ‖v‖ :=
    (second v y (ball_subset_closedBall hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
  have le : ‖S (ι v)‖ ≤ L * ‖v‖ := ((S.comp ι).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  have prod : ‖S (ι v)‖ * (L * ‖v‖) ≤ L * B := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv ((norm_nonneg (S.comp ι)).trans (le_max_left _ _))
  have bound (y) (hy : y ∈ ball z ρ) : ‖fderiv ℝ f y‖ ≤ K :=
    (ball_landau pos sm reg (norm_nonneg _) le cap high y hy).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left prod (by norm_num))) pos.le)
  have cmp := (convex_ball z ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (reg.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num))
    bound h₂.2.2 h₁.2.2
  unfold f at cmp
  rw [e.right_inv h₁.2.1, e.right_inv h₂.2.1, ← dist_eq_norm (e.symm q.1)] at cmp
  rw [mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_left (hu.dist_le_mul _ h₁.1 _ h₂.1) kn)

/-- No separate uniform bound on the strong norm is required. -/
theorem compact_product (B : ℝ) :
    ∃ K : Set F, IsCompact K ∧ ∀ v, ‖S (ι v)‖ * ‖v‖ ≤ B → ι v ∈ K := by
  let V := {v : E | ‖S (ι v)‖ * ‖v‖ ≤ B}
  let M := Real.sqrt (‖S.comp ι‖ * B)
  have val (v : V) (x : X) : ‖r.ev x (ι v)‖ ≤ M := by
    rw [← ev]
    apply ((S (ι v)).norm_coe_le_norm x).trans
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    refine (mul_le_mul_of_nonneg_left ((S.comp ι).le_opNorm v) (norm_nonneg (S (ι v)))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left v.property (norm_nonneg (S.comp ι))
  obtain ⟨C,hC⟩ := common_lipschitz (f := fun v : V => fun x => r.ev x (ι v)) val (by
    intro x
    obtain ⟨C,h⟩ := c.local_product lip S ev B x
    exact ⟨C,h.mono fun _ e v => e _ v.property⟩)
  refine ⟨_,(Little.compact_holder (X := X) (B := ℝ) r.pos r.lt (max C M)).image
    r.equiv.symm.continuous,fun v hv => ⟨r.equiv (ι v),?_,r.equiv.symm_apply_apply _⟩⟩
  refine ⟨?_, fun x => (val ⟨v,hv⟩ x).trans (le_max_right _ _)⟩
  intro x y
  rw [Real.rpow_one]
  exact (hC ⟨v,hv⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end ComplexCover.Coordinates
end Kahler
