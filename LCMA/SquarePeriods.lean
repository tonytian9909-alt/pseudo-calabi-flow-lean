module

public import LCMA.SmallQuotientBall
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An elliptic curve with a fixed embedded disc

The periods 8 and 8i leave room for a threefold enlargement of the
unit disc. Compactness follows by choosing representatives with both
coordinates in [0,8).
-/
@[expose] public section
noncomputable section
namespace LCMA.SquarePeriods
open Set Metric SmallQuotientBall

def lattice := (Submodule.span ℤ ({8, 8 * Complex.I} : Set ℂ)).toAddSubgroup
abbrev Curve := ℂ ⧸ lattice

theorem mem (z : ℂ) :
    z ∈ lattice ↔ ∃ a b : ℤ, (a : ℂ) * 8 + (b : ℂ) * (8 * Complex.I) = z := by
  change z ∈ Submodule.span ℤ ({8, 8 * Complex.I} : Set ℂ) ↔ _
  simp only [Submodule.mem_span_pair, zsmul_eq_mul]

private theorem integer_zero {a : ℤ} (h : |(a : ℝ)| < 1) : a = 0 := by
  by_contra ne
  have pos : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ne
  linarith

theorem short_period {z : ℂ} (hz : z ∈ lattice) (h : ‖z‖ < 8) : z = 0 := by
  obtain ⟨a,b,rfl⟩ := (mem z).mp hz
  have ha := (Complex.abs_re_le_norm _).trans_lt h
  have hb := (Complex.abs_im_le_norm _).trans_lt h
  norm_num [Complex.mul_re,Complex.mul_im] at ha hb
  rw [integer_zero ha, integer_zero hb]
  simp

instance discrete : DiscreteTopology lattice := by
  apply discreteTopology_of_isOpen_singleton_zero
  have eq : ({0} : Set lattice) = ball 0 8 := by
    ext x
    rw [mem_singleton_iff,mem_ball,dist_zero_right]
    exact ⟨fun h => by rw [h,norm_zero]; norm_num,
      fun h => Subtype.ext (short_period x.property h)⟩
  rw [eq]
  exact isOpen_ball

instance closed : IsClosed (lattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology

theorem chart : Chart lattice 1 := by
  intro y hy
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  rw [QuotientAddGroup.norm_mk,le_infDist ⟨0,lattice.zero_mem⟩]
  intro z hz
  by_contra! h
  have hdist := dist_triangle z y 0
  rw [dist_zero_right,dist_zero_right,dist_comm z] at hdist
  have eq := short_period hz (by linarith)
  simp [eq] at h

private theorem coord (s : ℝ) : |s - (⌊s/8⌋ : ℝ)*8| ≤ 8 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (s/8), Int.lt_floor_add_one (s/8)]

instance compact : CompactSpace Curve := by
  let q : ℂ → Curve := QuotientAddGroup.mk
  have un : univ = q '' closedBall 0 16 := by
    ext x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    let a := ⌊z.re/8⌋
    let b := ⌊z.im/8⌋
    let w := (a : ℂ) * 8 + (b : ℂ) * (8 * Complex.I)
    have hw : w ∈ lattice := (mem _).mpr ⟨a,b,rfl⟩
    refine iff_of_true (mem_univ _) ⟨z-w,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      norm_num [w,Complex.mul_re,Complex.mul_im,a,b]
      linarith [coord z.re,coord z.im]
    · unfold q
      rw [QuotientAddGroup.mk_sub,(QuotientAddGroup.eq_zero_iff _).mpr hw,sub_zero]
  exact ⟨un.symm ▸ (isCompact_closedBall (0:ℂ) 16).image
    (show Continuous q from QuotientAddGroup.continuous_mk)⟩

end LCMA.SquarePeriods
