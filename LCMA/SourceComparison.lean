module

public import LCMA.TestedLaplacian
public import LCMA.ContinuousResolvent
import Mathlib.Tactic.Ring

/-! # Order comparison for the resolvent error

A continuous majorant for the weighted source yields an a.e. bound,
without assuming continuity of u or Rₜu. For a trace majorant this
is the solution of the classical shifted trace equation.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht
local notation "S" => continuousResolvent w ν p ht

theorem l2Resolvent_domination {F : H} {G : C(X, ℝ)}
    (cap : ∀ᵐ x ∂b.probability ν, |F x| ≤ G x) :
    ∀ᵐ x ∂b.probability ν, |R F x| ≤ S G x := by
  have JG := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) G
  have hi : F ≤ J G := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [JG,cap] with x hx h
    exact (abs_le.mp h).2.trans_eq hx.symm
  have lo : -F ≤ J G := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [JG,cap,Lp.coeFn_neg F] with x hx h hn
    exact hn.trans_le ((neg_le_abs (F x)).trans (h.trans_eq hx.symm))
  have top := l2Resolvent_mono w ν p ht hi
  have bot := l2Resolvent_mono w ν p ht lo
  rw [map_neg] at bot
  rw [continuousResolvent_toLp] at top bot
  filter_upwards [(Lp.coeFn_le _ _).mpr top,(Lp.coeFn_le _ _).mpr bot,
    Lp.coeFn_neg (R F),ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) (S G)]
    with x up dn neg rep
  have lower : -(R F x) ≤ S G x := neg.symm.trans_le (dn.trans_eq rep)
  exact abs_le.mpr ⟨(neg_le_neg lower).trans_eq (neg_neg _), up.trans_eq rep⟩

variable {ν} in
theorem TestedLaplacian.error_bound {u : H} {f : X → ℝ} (h : TestedLaplacian ν g u f)
    {G : C(X, ℝ)}
    (cap : ∀ᵐ x ∂g.val.probability ν, Real.exp (b.ratio g.val x) * |f x| ≤ G x) :
    ∀ᵐ x ∂b.probability ν, |u x - R u x| ≤ t * S G x := by
  rw [← b.energy_volume w ν g, MovingSlice.ae_volume_iff] at cap
  let F (x : X) := -(Real.exp (b.ratio g.val x) * f x)
  have major : ∀ᵐ x ∂b.probability ν, ‖F x‖ ≤ G x := by
    simpa only [F, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using cap
  have mem : MemLp F 2 (b.probability ν) :=
    MemLp.of_bound (h.source_integrable w).aestronglyMeasurable ‖G‖
      (major.mono fun x hx => hx.trans ((le_abs_self _).trans (G.norm_coe_le_norm x)))
  have src := h.source_dual w mem.coeFn_toLp
  have eq := l2Resolvent_error w ν p ht u _ src
  have bound := l2Resolvent_domination w ν p ht (F := mem.toLp F) (G := G) (by
    filter_upwards [mem.coeFn_toLp,major] with x hx m
    rw [hx]
    exact m)
  have ae := Lp.coeFn_sub u (R u)
  rw [eq] at ae
  filter_upwards [bound,ae,Lp.coeFn_smul t (R (mem.toLp F))] with x bd diff sm
  have e : u x - R u x = t * R (mem.toLp F) x := diff.symm.trans sm
  rw [e, abs_mul, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left bd ht.le

end LCMA
