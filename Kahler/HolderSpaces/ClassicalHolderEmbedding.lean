module

public import Kahler.HolderSpaces.ClassicalHolder
import Kahler.SmoothJet
import Mathlib.Tactic.NormNum

/-! # From ordinary Hölder data to the little Hölder scale

The only obstruction at the original exponent is continuity of the
Hessian quotient across the diagonal. A strict loss of exponent gives
this continuity automatically. The embedding keeps the exact scalar
values and is compact for every strict gap.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little

theorem continuous_quotient_of_bound {D B : Type*} [MetricSpace D] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {M α β : ℝ} (hb : 0 < β) (gap : β < α)
    {f : D → B} (cap : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    Continuous (quotient β f) := by
  have h := continuous_of_pointwise_holder (A := Unit) (f := fun _ => f)
    (R := M) (hb.trans gap) (fun _ => continuous_const) (fun _ => cap)
  have q := continuous_quotient_of_gap (A := Unit) (f := fun _ => f)
    (M := M) hb gap h (fun _ => cap)
  exact q.comp ((continuous_const (y := ())).prodMk continuous_id)

end Kahler.Little

namespace Kahler.ComplexCover.Partition
open Little Set

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition) {α β : ℝ}
  (lip : ∀ i, ChartBiLip (a.e i)) (hb : 0 < β) (lt : β < 1)
  {f : X → ℝ}

/-- Membership at a fixed exponent is detected exactly by the top
derivative. The lower two fields are automatically Lipschitz on pieces. -/
def continuousSecond (β : ℝ) (f : X → ℝ) : Prop :=
  ∀ i, Continuous (quotient β (w.secondField f i))

def strongOfSecond (reg : a.Twice f) (q : w.continuousSecond β f) : w.Strong β := by
  let v := ofLipschitz hb lt (lipschitz_of_chartBiLip lip f reg).choose_spec
  have jets (i) : ∃ z : Jet β (w.piece i) ℝ,
      ∀ y : w.piece i, Jet.ev y z = f (a.e i y) := by
    let U := (a.e i).source
    have op := (a.e i).open_source
    have sub := w.piece_subset i
    have hk := w.piece_compact i
    have d : ContDiffOn ℝ 1 (f ∘ a.e i) U := (reg i).of_le (by norm_num)
    have d₁ : ContDiffOn ℝ 1 (fderiv ℝ (f ∘ a.e i)) U :=
      (reg i).fderiv_of_isOpen op (by norm_num)
    have c : Continuous (w.secondField f i) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((d₁.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
    let h := Little.lift _ c (q i)
    refine ⟨⟨(Jet.field hb lt hk op sub d, Jet.field hb lt hk op sub d₁, h),
      Jet.deriv_field hb lt hk op sub d d₁, ?_⟩, fun _ => rfl⟩
    exact .of_hasFDerivAt (f' := fderiv ℝ (f ∘ a.e i)) (fun _ => rfl) fun _ hx =>
      ((d₁.contDiffAt (op.mem_nhds (sub (interior_subset hx)))).differentiableAt
        one_ne_zero).hasFDerivAt
  exact ⟨(v,fun i => (jets i).choose),fun i y => ((jets i).choose_spec y).symm⟩

@[simp] theorem ev_strongOfSecond (reg : a.Twice f) (q : w.continuousSecond β f) (x : X) :
    ev x (w.inclusion β (w.strongOfSecond lip hb lt reg q)) = f x := rfl

include lip hb lt in
theorem exists_strong_iff (reg : a.Twice f) :
    (∃ z : w.Strong β, ∀ x, ev x (w.inclusion β z) = f x) ↔ w.continuousSecond β f := by
  constructor
  · rintro ⟨z, val⟩ i
    let j := w.pieceJet β i z
    have eq : w.secondField f i = ⇑(forget (Jet.second j)) :=
      funext (j.hessian_eq (w.piece_dense i) (a.e i).open_source (w.piece_subset i)
        (reg i) (fun y => (val _).symm.trans (w.ev_pieceJet z i y)))
    rw [eq]
    exact (increments (Jet.second j)).continuous.congr (increments_apply _)
  · intro q
    exact ⟨w.strongOfSecond lip hb lt reg q, fun _ => rfl⟩

omit [CompactSpace X] in
include hb in
theorem continuousSecond_of_gap (gap : β < α) (h : w.ChartHolder α f) :
    w.continuousSecond β f := by
  intro i
  obtain ⟨M, _, cap⟩ := h.2 i
  exact continuous_quotient_of_bound hb gap cap

variable (gap : β < α) (al : α < 1)

def classicalInclusion : w.ClassicalHolder α →ₗ[ℝ] w.Strong β where
  toFun u := w.strongOfSecond lip hb (gap.trans al) u.property.1
    (w.continuousSecond_of_gap hb gap (w.classical_reg u))
  map_add' _ _ := w.inclusion_injective _ (Little.sep _ _ fun _ => rfl)
  map_smul' _ _ := w.inclusion_injective _ (Little.sep _ _ fun _ => rfl)

/-- The constant is chosen before the potential. Only increments with
distance below one enter the existing chart coercivity theorem. -/
theorem classicalInclusion_bound :
    ∃ C : ℝ, ∀ u : w.ClassicalHolder α, ‖w.classicalInclusion lip hb gap al u‖ ≤ C * ‖u‖ := by
  let c := Coordinates.canonical w hb (gap.trans al)
  obtain ⟨K, hk, cap⟩ := c.bound_of_hessian lip Little.forget (fun _ _ => rfl) zero_lt_one
  refine ⟨K * 2, fun u => ?_⟩
  have low : ‖w.classicalValue α u‖ ≤ ‖u‖ := norm_fst_le u.val
  rw [mul_assoc, two_mul]
  refine le_trans (cap _ ‖u‖ (norm_nonneg _) ?_) (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl low) hk)
  intro i x y small
  have cmp : dist x y ^ α ≤ dist x y ^ β :=
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg small.le hb.le gap.le
  exact (w.classical_bound u i x y).trans
    ((mul_le_mul_of_nonneg_left cmp (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The bounded linear inclusion C²ᐧα → h²ᐧβ. -/
def classicalToStrong : w.ClassicalHolder α →L[ℝ] w.Strong β :=
  (w.classicalInclusion lip hb gap al).mkContinuous
    (w.classicalInclusion_bound lip hb gap al).choose
    (w.classicalInclusion_bound lip hb gap al).choose_spec

@[simp] theorem ev_classicalToStrong (u : w.ClassicalHolder α) (x : X) :
    ev x (w.inclusion β (w.classicalToStrong lip hb gap al u)) = w.classicalValue α u x := rfl

theorem classicalToStrong_injective : Function.Injective (w.classicalToStrong lip hb gap al) := by
  intro u v e
  exact w.classicalValue_injective (ContinuousMap.ext fun x =>
    congrArg (fun z => ev x (w.inclusion β z)) e)

/-- Factor through an intermediate exponent to obtain compactness. -/
theorem compact_classicalToStrong : IsCompactOperator (w.classicalToStrong lip hb gap al) := by
  obtain ⟨γ, lo, hi⟩ := exists_between gap
  have eq : ⇑(w.classicalToStrong lip hb gap al) =
      w.weaken hb lo ∘ w.classicalToStrong lip (hb.trans lo) hi al :=
    funext fun _ => w.inclusion_injective _ (Little.sep _ _ fun _ => rfl)
  rw [eq]
  exact (w.compact_weaken hb lo).comp_clm _

end Kahler.ComplexCover.Partition
