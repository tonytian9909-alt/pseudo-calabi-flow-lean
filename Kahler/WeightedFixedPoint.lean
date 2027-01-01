module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Contraction on a time-dependent ball of continuous paths

The metric is the supremum after division by a strictly positive weight.
Only values on the compact set enter the hypotheses, including when the
map is defined on all paths and only preserves continuity locally.
-/
@[expose] public section
noncomputable section
namespace Kahler.WeightedPath
open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {w : ℝ → ℝ} {r : ℝ}

def Ball (I : Set ℝ) (w : ℝ → ℝ) (r : ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u I ∧ ∀ t ∈ I, ‖u t‖ ≤ w t * r

def Close (I : Set ℝ) (w : ℝ → ℝ) (d : ℝ) (u v : ℝ → E) : Prop :=
  ∀ t ∈ I, ‖u t - v t‖ ≤ w t * d

theorem fixed [CompleteSpace E] (hc : IsCompact I) (hw : ContinuousOn w I)
    (hp : ∀ t ∈ I, 0 < w t) (hr : 0 ≤ r) (A : (ℝ → E) → ℝ → E)
    (map : ∀ u, Ball I w r u → Ball I w r (A u))
    (lip : ∀ u v, Ball I w r u → Ball I w r v → ∀ d : ℝ, 0 ≤ d →
      Close I w d u v → Close I w (d / 2) (A u) (A v)) :
    ∃ u, Ball I w r u ∧ EqOn (A u) u I := by
  classical
  let : CompactSpace ↥I := isCompact_iff_compactSpace.mp hc
  let S := closedBall (0 : C(I, E)) r
  have : Nonempty S := ⟨⟨0, mem_closedBall_self hr⟩⟩
  let : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let lift (a : S) (t : ℝ) := if h : t ∈ I then w t • a.val ⟨t,h⟩ else 0
  have val (a : S) (t : ℝ) (ht : t ∈ I) : lift a t = w t • a.val ⟨t,ht⟩ :=
    dite_eq_left ht
  have bound (a : S) : Ball I w r (lift a) := by
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuousOn_iff_continuous_domRestrict.mp hw).smul a.val.continuous).congr
        (fun t => (val a _ t.property).symm)
    · intro t ht
      rw [val a t ht, norm_smul, Real.norm_of_nonneg (hp t ht).le]
      exact mul_le_mul_of_nonneg_left ((a.val.norm_coe_le_norm _).trans
        (show ‖a.val‖ ≤ r by simpa only [S, mem_closedBall, dist_zero_right] using a.property)) (hp t ht).le
  let B (a : S) : C(I, E) :=
    ⟨fun t => (w t.val)⁻¹ • A (lift a) t.val,
      ((continuousOn_iff_continuous_domRestrict.mp hw).inv₀
        (fun t => (hp t t.property).ne')).smul
        (continuousOn_iff_continuous_domRestrict.mp (map _ (bound a)).1)⟩
  have bval (a : S) (t : I) : w t.val • B a t = A (lift a) t.val :=
    smul_inv_smul₀ (hp t t.property).ne' _
  have bm (a : S) : B a ∈ S := by
    change B a ∈ closedBall (0 : C(I, E)) r
    rw [mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hr]
    intro t
    have h := (map _ (bound a)).2 _ t.property
    rw [← bval a t, norm_smul, Real.norm_of_nonneg (hp t t.property).le] at h
    exact (mul_le_mul_iff_right₀ (hp t t.property)).mp h
  let F (a : S) : S := ⟨B a, bm a⟩
  have contr : ContractingWith (1/2) F := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_⟩
    have cl : Close I w (dist a b) (lift a) (lift b) := by
      intro t ht
      rw [val a t ht, val b t ht, ← smul_sub, norm_smul, Real.norm_of_nonneg (hp t ht).le,
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (hp t ht).le
    change dist (B a) (B b) ≤ _
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    have h := lip _ _ (bound a) (bound b) _ dist_nonneg cl _ t.property
    rw [← bval a t, ← bval b t, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hp t t.property).le, ← dist_eq_norm] at h
    have hh := (mul_le_mul_iff_right₀ (hp t t.property)).mp h
    norm_num
    linarith
  let x := contr.fixedPoint F
  have eq : B x = x.val := congrArg Subtype.val contr.fixedPoint_isFixedPt
  refine ⟨lift x, bound x, fun t ht => ?_⟩
  rw [val x t ht, ← bval x ⟨t,ht⟩, eq]

omit [NormedSpace ℝ E] in
/-- A sharp estimate in the same weighted metric, obtained at the
maximum of the scaled difference. -/
theorem estimate (hc : IsCompact I) (hw : ContinuousOn w I) (hp : ∀ t ∈ I, 0 < w t)
    {u v : ℝ → E} (hu : ContinuousOn u I) (hv : ContinuousOn v I) {b : ℝ}
    (step : ∀ d : ℝ, 0 ≤ d → Close I w d u v → Close I w (b + d/2) u v) :
    Close I w (2*b) u v := by
  intro t ht
  obtain ⟨s, hs, h⟩ := hc.exists_isMaxOn ⟨t,ht⟩
    ((hu.sub hv).norm.div hw (fun x hx => (hp x hx).ne'))
  let d := ‖u s - v s‖ / w s
  have cl : Close I w d u v := by
    intro j hj
    rw [mul_comm]
    exact (div_le_iff₀ (hp j hj)).mp (h hj)
  have aux := step d (div_nonneg (norm_nonneg _) (hp s hs).le) cl s hs
  rw [mul_comm] at aux
  have hd : d ≤ b + d/2 := (div_le_iff₀ (hp s hs)).mpr aux
  exact (cl t ht).trans (mul_le_mul_of_nonneg_left (by linarith) (hp t ht).le)

end Kahler.WeightedPath
