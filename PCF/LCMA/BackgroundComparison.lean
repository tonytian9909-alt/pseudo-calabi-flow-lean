module

public import PCF.LCMA.DistanceCaps
public import Kahler.OrbitSmooth
public import Kahler.SmoothPotential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The two different uses of background distance in (2.24e)

The first inequality localizes a fixed rescaled ball. The second gives
an explicit radius for the oscillation recurrence. Only the threshold
for using a local barrier can depend on the rescaled radius.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover Set Filter
open scoped Topology

variable {H X : Type*} [MetricSpace X] {d : Family H X}
  {δ : H → ℝ → X → X → ℝ} {F : ℝ}

structure DistanceComparison (d : Family H X) (F : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop where
  metric : ∀ h, (∀ x, |d.F h x| ≤ F) → HeatDistance (δ h) 1
  lower : ∃ D τ : ℝ, 0 < D ∧ 0 < τ ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
    ∀ r, 0 < r → r ≤ 1 → ∀ x y, dist x y ≤ D * r ^ τ * δ h r x y
  upper : ∃ L k : ℝ, 0 < L ∧ 0 < k ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
    ∀ r, 0 < r → r ≤ 1 → ∀ x y, δ h r x y ≤ L / r ^ k * dist x y

theorem DistanceComparison.background (e : DistanceComparison d F δ) : BackgroundBalls d F δ := by
  obtain ⟨L,k,hl,hk,bound⟩ := e.upper
  refine ⟨(2*L)⁻¹,k,by positivity,hk,?_⟩
  intro h hf r hr hi x y near
  refine (bound h hf r hr hi x y).trans_lt ?_
  have hp : 0 < r ^ k := by positivity
  refine (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ L / r ^ k)).trans_lt ?_
  field_simp
  norm_num

theorem DistanceComparison.continuous (e : DistanceComparison d F δ)
    (h : H) (hf : ∀ x, |d.F h x| ≤ F) (r : ℝ) (hr : 0 < r) (hi : r ≤ 1)
    (z : X) : Continuous (δ h r z) := by
  obtain ⟨L,k,hl,_,bound⟩ := e.upper
  have tr := (e.metric h hf).triangle r hr hi
  refine LipschitzWith.continuous (K := ⟨L / r ^ k,by positivity⟩) ?_
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq]
  refine (abs_le.mpr ?_).trans (bound h hf r hr hi x y)
  have a := tr z y x
  rw [(e.metric h hf).symm r hr hi y x] at a
  constructor <;> linarith only [tr z x y,a]

/-- Positivity of the shrinking exponent is essential. -/
theorem DistanceComparison.localize (e : DistanceComparison d F δ)
    {U R : ℝ} (hu : 0 < U) (hr : 0 < R) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
      ∀ r, 0 < r → r ≤ T → ∀ z, {x | δ h r z x < R} ⊆ {x | dist z x < U} := by
  obtain ⟨D,τ,hd,ht,bound⟩ := e.lower
  have c : ContinuousAt (fun t : ℝ => D * t ^ τ * R) 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const 0 τ (.inr ht.le))).mul continuousAt_const
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, D * t ^ τ * R < U :=
    tendsto_nhdsWithin_of_tendsto_nhds c (eventually_lt_nhds
      (by simpa [Real.zero_rpow ht.ne'] using hu : D * (0:ℝ) ^ τ * R < U))
  obtain ⟨T,small,tp⟩ := (sm.and self_mem_nhdsWithin).exists
  have tp : 0 < T := tp
  refine ⟨min T 1,lt_min tp zero_lt_one,min_le_right _ _,?_⟩
  intro h hf r rp rt z x hx
  refine (bound h hf r rp (rt.trans (min_le_right _ _)) z x).trans_lt ?_
  refine (mul_lt_mul_of_pos_left hx (by positivity : 0 < D * r ^ τ)).trans_le ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow rp.le (rt.trans (min_le_left _ _)) ht.le) hd.le) hr.le).trans small.le

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ X}
  {b : a.Potential} {p : H → b.SameClass}

/-- The part of (3.1b) needed on a fixed background ball. -/
def FixedBarriers (d : Family H X) (p : H → b.SameClass) (F : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ C U T : ℝ, 0 < C ∧ 0 < U ∧ 0 < T ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ T → ∀ q,
      ∃ v : X → ℝ, a.TwiceOn {x | dist q x < U} v ∧ v q ≤ C ∧ ∀ x, dist q x < U →
        δ h r q x ≤ v x ∧ (p h).val.HessianUpperAt v (C/r) x ∧
          ((p h).val.Smooth → a.SmoothAt v x)

theorem FixedBarriers.bounds (fixed : FixedBarriers d p F δ)
    (e : DistanceComparison d F δ) : DistanceBounds d p F δ := by
  obtain ⟨C,U,T,hc,hu,ht,barr⟩ := fixed
  refine ⟨C,hc,?_⟩
  intro R hr
  obtain ⟨t,hp,_,incl⟩ := e.localize hu (zero_lt_one.trans_le hr)
  refine ⟨min T t,lt_min ht hp,?_⟩
  intro h hf r rp rt q
  have sub := incl h hf r rp (rt.trans (min_le_right _ _)) q
  obtain ⟨v,hv,center,est⟩ := barr h hf r rp (rt.trans (min_le_left _ _)) q
  exact ⟨v,fun i => (hv i).mono (inter_subset_inter_right _ (preimage_mono sub)),
    center,fun x hx => ⟨(est x (sub hx)).1,(est x (sub hx)).2.1⟩⟩

end PCF.LCMA
