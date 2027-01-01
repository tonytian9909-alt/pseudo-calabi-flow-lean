module

public import Kahler.Parabolic.SpatialDerivativeLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Time interpolation for a spatial Hessian

If the slices have C²⁺ᵅ bound K and the velocity has spatial Hölder
seminorm L, the mixed second derivatives have time exponent α/2. Only
the spatial oscillation of the velocity matters. The estimate is local
at the parabolic scale and works on any real normed space.
-/
@[expose] public section
noncomputable section
namespace Kahler.Spatial
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {α K L ρ s t : ℝ} {v w x : E} {f : E → ℝ}

def mixed (f : E → ℝ) (w v x : E) :=
  lineDeriv ℝ (fun y => lineDeriv ℝ f y w) x v

private theorem step_le (hρ : 0 < ρ) (hv : ‖v‖ ≤ 1) : ‖ρ • v‖ ≤ ρ := by
  rw [norm_smul, Real.norm_of_nonneg hρ.le]
  exact mul_le_of_le_one_right hρ.le hv

private theorem along (hρ : 0 < ρ) (hv : ‖v‖ ≤ 1) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖r • (ρ • v)‖ ≤ ρ := by
  rw [norm_smul, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (step_le hρ hv)

theorem Bound.mixed_remainder (h : Bound α U K 2 f) (op : IsOpen U)
    (ha : 0 < α) (hk : 0 ≤ K) (hρ : 0 < ρ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (room : ∀ y, ‖y-x‖ ≤ 2*ρ → y ∈ U) :
    |quotient (quotient f v ρ) w ρ x - mixed f w v x| ≤ 2 * K * ρ ^ α := by
  let V : Set E := {y | ‖y-x‖ ≤ ρ}
  have fit : Fits V x w ρ := by
    intro r hr
    change ‖x + r • (ρ • w) - x‖ ≤ ρ
    rw [add_sub_cancel_left]
    exact along hρ hw hr
  have maps (y) (hy : y ∈ V) : Fits U y v ρ := by
    intro r hr
    apply room
    rw [add_sub_right_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hy (along hρ hv hr))
  obtain ⟨g,d,b⟩ := h.2 w hw
  obtain ⟨G,D,H⟩ := b.2 v hv
  have dq (y) (hy : y ∈ V) : HasLineDerivAt ℝ (quotient f v ρ) (quotient g v ρ y) y w := by
    have l := d _ (maps y hy).start
    have r := d _ (maps y hy).stop
    unfold HasLineDerivAt at l r ⊢
    simpa only [quotient, Pi.sub_apply, add_right_comm y (ρ • v)] using!
      ((r.sub l).const_mul ρ⁻¹)
  have hx := (maps x fit.start).start
  have e : mixed f w v x = G x := by
    unfold mixed
    exact ((D x hx).congr_of_eventuallyEq
      (Eventually.mono (op.mem_nhds hx) fun _ hy => (d _ hy).lineDeriv)).lineDeriv
  have first := (H.zero.quotient_bound D maps hρ.ne').remainder ha hk dq fit hρ.ne'
  have last := H.zero.remainder ha hk D (maps x fit.start) hρ.ne'
  rw [e, two_mul, add_mul]
  refine (abs_sub_le _ (quotient g v ρ x) _).trans (add_le_add (first.trans ?_) (last.trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (step_le hρ hw) ha.le) hk
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (step_le hρ hv) ha.le) hk

variable {u p : ℝ → E → ℝ}

/-- The two time slices suffice for K. The seminorm L is required at
intermediate times, with no upper bound on any additive function of time. -/
theorem mixed_time_holder (op : IsOpen U) (ha : 0 < α) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hst : s < t) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (room : ∀ y, ‖y-x‖ ≤ 2*Real.sqrt (t-s) → y ∈ U)
    (hs : Bound α U K 2 (u s)) (ht : Bound α U K 2 (u t))
    (d : ∀ a ∈ Icc s t, ∀ y ∈ U, HasDerivAt (fun r => u r y) (p a y) a)
    (hp : ∀ a ∈ Ioo s t, ∀ y ∈ U, ∀ z ∈ U, |p a y - p a z| ≤ L * ‖y-z‖ ^ α) :
    |mixed (u t) w v x - mixed (u s) w v x| ≤ (4*K + 2*L) * (t-s) ^ (α/2) := by
  let ρ := Real.sqrt (t-s)
  have hρ : 0 < ρ := Real.sqrt_pos_of_pos (sub_pos.mpr hst)
  have time : t-s = ρ^2 := (Real.sq_sqrt (sub_nonneg.mpr hst.le)).symm
  have points (y) (h : ‖y-x‖ ≤ ρ) : y ∈ U ∧ y + ρ • v ∈ U := by
    refine ⟨room y (h.trans (by change ρ ≤ 2*ρ; linarith)), room _ ?_⟩
    rw [add_sub_right_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add h (step_le hρ hv))
  let q (a : ℝ) := quotient (u a) v ρ
  have small (y) (hy : ‖y-x‖ ≤ ρ) : |q t y - q s y| ≤ ρ * (L * ρ ^ α) := by
    obtain ⟨l,r⟩ := points y hy
    have diff (a) (ha : a ∈ Icc s t) : HasDerivAt (fun j => q j y) (quotient (p a) v ρ y) a :=
      ((d a ha _ r).sub (d a ha _ l)).const_mul ρ⁻¹
    obtain ⟨a,h,e⟩ := exists_hasDerivAt_eq_slope _ _ hst
      (fun a ha => (diff a ha).continuousAt.continuousWithinAt)
      (fun a ha => diff a (Ioo_subset_Icc_self ha))
    have eq : q t y - q s y = ρ * (p a (y + ρ • v) - p a y) := by
      rw [← (eq_div_iff (sub_pos.mpr hst).ne').mp e, time, quotient]
      field_simp
    rw [eq, abs_mul, abs_of_pos hρ]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    refine (hp _ h _ r _ l).trans (mul_le_mul_of_nonneg_left ?_ hl)
    rw [add_sub_cancel_left]
    exact Real.rpow_le_rpow (norm_nonneg _) (step_le hρ hv) ha.le
  have mid : |quotient (q t) w ρ x - quotient (q s) w ρ x| ≤ 2 * L * ρ ^ α := by
    rw [quotient, quotient, ← mul_sub, sub_sub_sub_comm, abs_mul, abs_of_pos (inv_pos.mpr hρ)]
    have left := small (x + ρ • w) (by rw [add_sub_cancel_left]; exact step_le hρ hw)
    have right := small x (by simpa using hρ.le)
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add left right))
      (inv_pos.mpr hρ).le).trans_eq ?_
    field_simp
    ring
  have last := hs.mixed_remainder op ha hk hρ hv hw room
  have first := ht.mixed_remainder op ha hk hρ hv hw room
  rw [abs_sub_comm] at first
  have pow : (t-s) ^ (α/2) = ρ ^ α := by
    rw [show α/2 = 1/2 * α by ring, Real.rpow_mul (sub_nonneg.mpr hst.le), ← Real.sqrt_eq_rpow]
  rw [pow]
  refine (abs_sub_le _ (quotient (q t) w ρ x) _).trans
    (add_le_add first ((abs_sub_le _ (quotient (q s) w ρ x) _).trans
      (add_le_add mid last)) |>.trans_eq ?_)
  ring

end Kahler.Spatial
