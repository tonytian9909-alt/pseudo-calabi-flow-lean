module

public import LCMA.ProjectedLevel
public import Kahler.RelativeDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tian–Zheng Claim 5.16

The smaller hyperconvex domain has the capacity bound even on its closure.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover InverseCapacity Set MeasureTheory
open scoped ContDiff

variable {m : ℕ} {κ X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] {a : ComplexCover (Fin (m+1)) κ X}
  {b g : a.Potential} {i : κ} {d χ : X → ℝ} {r I M A R L C τ c : ℝ}
  {Ω : Set (Fin m → ℂ)}
local notation "Y" => (Fin m → ℂ)
local notation "E" => projectedEnergy a i χ
local notation "π₀" => a.planeProjection i
local notation "μ₀" => b.probability MeasureTheory.volume

variable (b) in
/-- The factor (c/3)⁻ᵐ is the sole loss in shrinking. -/
def nestingConstant (L C τ c : ℝ) : ℝ :=
  ((c/3)^m)⁻¹ * projectedConstant b L C τ

theorem nestingConstant_pos [Nonempty X] (hm : 0 < m)
    (hl : 0 < L) (hC : 0 < C) (ht : 0 < τ) (hc : 0 < c) :
    0 < nestingConstant b L C τ c :=
  mul_pos (by positivity) (projectedConstant_pos b hm hl hC ht)

namespace ProjectionStep
variable [Nonempty X] (step : ProjectionStep b g i d r I M A R L C τ c χ)
include step

theorem gain_on_projection (hr : 0 < r) (hi : I < M) (hm : 0 < M) (hd : Continuous d)
    (src : {x | d x ≤ 8*M} ⊆ (a.e i).target)
    (O : Set Y) (op : IsOpen O) (inc : (π₀) '' {x | d x ≤ 8*M} ⊆ O)
    (u : Y → ℝ) (sm : ContDiff ℝ ∞ u) (p : ContinuousPSHOn O u)
    (neg : ∀ y ∈ (π₀) '' {x | d x ≤ 8*M}, u y < 0)
    (contact : ∀ y ∈ {y | τ ≤ (E) y}, u y ≤ -(1/2:ℝ)) :
    ∀ y ∈ (π₀) '' {x | d x < I}, u y ≤ -c := by
  let U := (a.e i).target ∩ (π₀) ⁻¹' O
  have ou : IsOpen U :=
    (a.planeProjection_continuousOn i).isOpen_inter_preimage (a.e i).open_target op
  have sub : {x | d x ≤ 8*M} ⊆ U := fun x hx => ⟨src hx,inc ⟨x,hx,rfl⟩⟩
  obtain ⟨reg,upper⟩ := g.upper_neg_projection (i := i) (U := U) inter_subset_left op
    (fun _ hx => hx.2) ((sm.of_le (by simp)).contDiffOn) p
  exact step.inner_bound hr hi hm hd ou sub reg
    (fun x hx => neg _ ⟨x,hx.le,rfl⟩) (fun _ hx => upper _ (sub hx.le))
    (fun y hy => contact y hy.le)

/-- The same domain works for every choice of the local operator
satisfying the Bedford–Taylor weak limit property. -/
theorem subdomain (ref : RelativeReferences m) (hm : 0 < m) (hr : 0 < r)
    (ht : 0 < τ) (hc : 0 < c) (hi : I < M) (mid : 0 < M)
    (large : 8*M < R) (gap : A < R) (hd : Continuous d)
    (conn : IsConnected {x | d x < I}) (src : {x | d x < R} ⊆ (a.e i).target)
    (dom : Hyperconvex Ω) (inc : (π₀) '' {x | d x < R} ⊆ Ω) :
    ∃ V : Set Y, Hyperconvex V ∧ (π₀) '' {x | d x < I} ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      ∀ MA, LocalOperator Ω MA →
        relativeCapacity (psh Ω) MA (Subtype.val ⁻¹' closure V) ≤
          ENNReal.ofReal (nestingConstant b L C τ c * (μ₀).real {x | d x < 1} / r^(m+1)) := by
  have ds : {x | d x < A} ⊆ {x | d x < R} := fun _ h => lt_trans h gap
  have hs := ds.trans src
  have small : {x | d x < I} ⊆ {x | d x < M} := fun _ h => lt_trans h hi
  have pos : 0 < (μ₀).real {x | d x < M} := by
    exact ENNReal.toReal_pos ((isOpen_lt hd continuous_const).measure_ne_zero _
      (conn.nonempty.mono small)) (measure_ne_top _ _)
  let H : Set Y := {y | τ/2 ≤ (E) y}
  let F : Set Y := {y | τ ≤ (E) y}
  have fs : F ⊆ H := fun _ hy => le_trans (half_le_self ht.le) hy
  obtain ⟨smooth,_,ch,sub⟩ := step.level ht hs
  have fo : H ⊆ Ω := sub.trans ((image_mono (step.cutoff.support.trans ds)).trans inc)
  have co : IsCompact (Subtype.val ⁻¹' H : Set Ω) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' ch (by rwa [Subtype.range_coe])
  have cf : IsCompact F := ch.of_isClosed_subset (isClosed_le continuous_const smooth.continuous) fs
  have ne : (interior (Subtype.val ⁻¹' H : Set Ω)).Nonempty := by
    obtain ⟨y,hy⟩ := step.interior_nonempty ht hs pos
    exact ⟨⟨y,fo (interior_subset hy)⟩,interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_subtypeVal) hy⟩
  have contact (x : Ω) (hx : x.val ∈ F) : x ∈ interior (Subtype.val ⁻¹' H : Set Ω) := by
    have openSub : {z : Ω | τ/2 < (E) z} ⊆ (Subtype.val ⁻¹' H : Set Ω) :=
      fun z hy => le_of_lt (show τ/2 < (E) z from hy)
    exact interior_maximal openSub
      (isOpen_lt continuous_const (smooth.continuous.comp continuous_subtypeVal))
      ((half_lt_self ht).trans_le hx)
  have outer : {x | d x ≤ 8*M} ⊆ {x | d x < R} := fun _ h => lt_of_le_of_lt h large
  have mk : {x | d x < I} ⊆ {x | d x ≤ 8*M} := fun _ h =>
    (lt_trans (small h) (by linarith only [mid] : M < 8*M)).le
  have pc := (a.planeProjection_continuousOn i).mono (outer.trans src)
  have ck := (isClosed_le hd (continuous_const (y := 8*M))).isCompact.image_of_continuousOn pc
  obtain ⟨V,hv,inner,cv,vo,bound⟩ := ref.shrink hm dom co ne ck
    ((image_mono outer).trans inc) cf (fs.trans fo) contact
    (conn.image _ (pc.mono mk)) (image_mono mk) hc
    (step.gain_on_projection hr hi mid hd (outer.trans src))
  refine ⟨V,hv,inner,cv,vo,fun MA ma => ?_⟩
  have cap := step.capacity Ω dom.isOpen inc MA ma.test
  refine (bound MA ma).trans ((mul_le_mul_right cap _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold nestingConstant
  congr 1
  ring

end ProjectionStep
end LCMA
