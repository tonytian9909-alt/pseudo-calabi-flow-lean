module

public import Kahler.HolderSpaces.LittleHolder
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Pointwise operations on little Hölder spaces

A bounded bilinear pairing acts on little Hölder functions with at most
twice its operator norm. Locally Lipschitz maps preserve the vanishing of
the normalized increments at each point of the diagonal.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter
open scoped Topology

variable {X E F G : Type*} [MetricSpace X] {β : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem quotient_pair (β : ℝ) (L : E →L[ℝ] F →L[ℝ] G) (u : X → E) (v : X → F)
    (z : X × X) :
    quotient β (fun x => L (u x) (v x)) z =
      L (u z.1) (quotient β v z) + L (quotient β u z) (v z.2) := by
  simp only [quotient, map_smul, map_sub, smul_apply, sub_apply, ← smul_add, sub_add_sub_cancel]

def pair (L : E →L[ℝ] F →L[ℝ] G) (u : Space β X E) (v : Space β X F) :
    Space β X G := by
  refine lift (fun x => L (forget u x) (forget v x))
    ((L.continuous.comp (forget u).continuous).clm_apply (forget v).continuous) ?_
  have c : Continuous (fun z : X × X =>
      L (forget u z.1) (increments v z) + L (increments u z) (forget v z.2)) :=
    ((L.continuous.comp ((forget u).continuous.comp continuous_fst)).clm_apply
      (increments v).continuous).add ((L.continuous.comp (increments u).continuous).clm_apply
        ((forget v).continuous.comp continuous_snd))
  exact c.congr fun z => by rw [increments_apply, increments_apply, quotient_pair]

@[simp] theorem ev_pair (L : E →L[ℝ] F →L[ℝ] G) (u : Space β X E) (v : Space β X F)
    (x : X) : ev x (pair L u v) = L (ev x u) (ev x v) := rfl

section Compact
variable [CompactSpace X]

theorem norm_pair_le (L : E →L[ℝ] F →L[ℝ] G) (u : Space β X E) (v : Space β X F) :
    ‖pair L u v‖ ≤ 2 * ‖L‖ * ‖u‖ * ‖v‖ := by
  have bound {a : E} {b : F} (ha : ‖a‖ ≤ ‖u‖) (hb : ‖b‖ ≤ ‖v‖) :
      ‖L a b‖ ≤ ‖L‖ * ‖u‖ * ‖v‖ :=
    (L.le_opNorm₂ a b).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg L))
      hb (norm_nonneg _) (by positivity))
  have hn : 0 ≤ ‖L‖ * ‖u‖ * ‖v‖ := by positivity
  rw [mul_assoc 2, mul_assoc 2, two_mul, norm_def, max_le_iff,
    ContinuousMap.norm_le _ (add_nonneg hn hn), ContinuousMap.norm_le _ (add_nonneg hn hn)]
  constructor
  · intro x
    exact (bound (norm_ev_le u x) (norm_ev_le v x)).trans (le_add_of_nonneg_right hn)
  · intro z
    rw [increments_apply]
    change ‖quotient β (fun x => L (forget u x) (forget v x)) z‖ ≤ _
    rw [quotient_pair]
    exact (norm_add_le _ _).trans (add_le_add
      (bound (norm_ev_le u z.1) (norm_quotient_le v z))
      (bound (norm_quotient_le u z) (norm_ev_le v z.2)))

/-- Lift a bounded bilinear pairing, including evaluations of linear maps. -/
def bilinear (L : E →L[ℝ] F →L[ℝ] G) :
    Space β X E →L[ℝ] Space β X F →L[ℝ] Space β X G := by
  let a := LinearMap.mk₂ ℝ (pair (β := β) (X := X) L)
    (by intros; apply sep; intro x; simp)
    (by intros; apply sep; intro x; simp)
    (by intros; apply sep; intro x; simp)
    (by intros; apply sep; intro x; simp)
  exact a.mkContinuous₂ (2 * ‖L‖) (norm_pair_le L)

@[simp] theorem ev_bilinear (L : E →L[ℝ] F →L[ℝ] G) (u : Space β X E)
    (v : Space β X F) (x : X) : ev x (bilinear L u v) = L (ev x u) (ev x v) := rfl

def mul (u : Space β X ℝ) : Space β X ℝ →L[ℝ] Space β X ℝ :=
  bilinear (ContinuousLinearMap.mul ℝ ℝ) u

@[simp] theorem ev_mul (u v : Space β X ℝ) (x : X) :
    ev x (mul u v) = ev x u * ev x v := rfl

end Compact

/-- Postcomposition only needs a Lipschitz bound near each value of `u`. -/
def postcomp {f : E → F} (hf : LocallyLipschitz f) (u : Space β X E) : Space β X F := by
  have c := hf.continuous.comp (forget u).continuous
  refine lift (f ∘ forget u) c (continuous_iff_continuousAt.mpr ?_)
  rintro ⟨x,y⟩
  by_cases e : x = y
  · subst y
    obtain ⟨K, s, hs, hk⟩ := hf (forget u x)
    have small := (((increments u).continuous.tendsto (x,x)).norm.const_mul (K : ℝ))
    rw [increments_apply, quotient_diag, norm_zero, mul_zero] at small
    rw [ContinuousAt, quotient_diag, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    have h := (forget u).continuous.continuousAt (x := x) |>.preimage_mem_nhds hs
    filter_upwards [continuousAt_fst.preimage_mem_nhds h, continuousAt_snd.preimage_mem_nhds h]
      with z h₁ h₂
    have b := hk.dist_le_mul (forget u z.1) h₁ (forget u z.2) h₂
    rw [dist_eq_norm, dist_eq_norm] at b
    rw [increments_apply, norm_quotient, norm_quotient, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right b (Real.rpow_nonneg dist_nonneg _)
  · have d := (continuous_fst.dist continuous_snd :
        Continuous (fun z : X × X => dist z.1 z.2)).continuousAt (x := (x,y))
    have hd := dist_pos.mpr e
    exact ((d.rpow_const (p := β) (.inl hd.ne')).inv₀
      (Real.rpow_pos_of_pos hd β).ne').smul
        (((c.comp continuous_fst).sub (c.comp continuous_snd)).continuousAt)

@[simp] theorem ev_postcomp {f : E → F} (hf : LocallyLipschitz f) (u : Space β X E)
    (x : X) : ev x (postcomp hf u) = f (ev x u) := rfl

def exp (u : Space β X ℝ) : Space β X ℝ :=
  postcomp Real.contDiff_exp.locallyLipschitz u

@[simp] theorem ev_exp (u : Space β X ℝ) (x : X) :
    ev x (exp u) = Real.exp (ev x u) := rfl

end Kahler.Little
