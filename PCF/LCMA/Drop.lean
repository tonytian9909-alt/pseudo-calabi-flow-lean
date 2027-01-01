module

public import PCF.LCMA.Block
public import Kahler.CoverResolvent
import Kahler.ParabolicExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-step drop in Tian–Zheng, Claim 2.4

The tangent to log at 1/2 gives a linear comparison before averaging.
Consequently the two columns can carry arbitrary common convex weights.
The correction β is averaged with precisely the same weights.
-/
@[expose] public section
namespace PCF.LCMA.Averaging
open Kahler Set Filter

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

private theorem log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ 2 * (x / y) - 1 - Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (div_pos hx hy))
  rw [Real.log_mul (by norm_num) (div_pos hx hy).ne', Real.log_div hx.ne' hy.ne'] at h
  linarith only [h]

/-- Convex combinations preserve an affine lower bound involving the
first column's Laplacian and the second column's values. -/
theorem Block.affine_lower {f u : ℝ → X → ℝ} {l r q α : ℝ} {F U L D : X → ℝ}
    (h : Block f u l r F U) (g : a.Potential)
    (each : ∀ t, l ≤ t → t ≤ r → ∃ β ∈ Icc 0 q, a.Twice (f t) ∧
      ∀ x, L x ≤ u t x + α * g.laplacian (f t) x + β * D x) :
    ∃ β ∈ Icc 0 q, a.Twice F ∧ ∀ x, L x ≤ U x + α * g.laplacian F x + β * D x := by
  induction h with
  | single lo hi => exact each _ lo hi
  | @mix F U G V _ _ p s hp hs sum ih ik =>
    obtain ⟨b,hb,hF,left⟩ := ih
    obtain ⟨d,hd,hG,right⟩ := ik
    refine ⟨p * b + s * d, convex_Icc (𝕜 := ℝ) 0 q hb hd hp hs sum, hF.linear hG p s, ?_⟩
    intro x
    calc
      L x = p * L x + s * L x := by rw [← add_mul, sum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (left x) hp)
        (mul_le_mul_of_nonneg_left (right x) hs)
      _ = _ := by rw [g.laplacian_linear hF hG]; ring

variable [CompactSpace X]

private theorem maximum (g : a.Potential) {u : X → ℝ} (hu : a.Twice u) (x : X) :
    ∃ y, u x ≤ u y ∧ g.laplacian u y ≤ 0 := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩
    (a.continuous_test hu).continuousOn
  have neg : a.Twice (fun z => -u z) := fun i => (hu i).neg
  have min : IsLocalMin (fun z => -u z) y :=
    Eventually.of_forall fun z => neg_le_neg (hy (mem_univ z))
  have h := g.laplacian_nonneg_of_isLocalMin neg min
  have e : g.laplacian (fun z => -u z) y = -g.laplacian u y := by
    simpa only [neg_one_mul, zero_mul, add_zero] using! g.laplacian_linear hu hu (-1) 0 y
  exact ⟨y,hy (mem_univ x), neg_nonneg.mp (h.trans_eq e)⟩

/-- The loss from removing the correction at the maximum and at the
evaluation point is at most 2Bq. No lower bound on the scale is needed. -/
theorem drop {f A : ℝ → X → ℝ} (g : ℝ → a.Potential) {B C n δ q : ℝ}
    (hb : 0 ≤ B) (hn : 0 ≤ n) (hd : 0 < δ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (small : C * δ + n * q ≤ 1 / 2)
    (hf : ∀ t, 0 < t → t ≤ 1 → a.Twice (f t))
    (bound : ∀ t, 0 < t → t ≤ 1 → ∀ x, |f t x| ≤ B)
    (pos : ∀ t, 0 < t → t ≤ 1 → ∀ x, 0 < A t x)
    (smooth : ∀ t, 0 < t → t ≤ 1 → a.Twice (fun x => Real.log (A t x)))
    (rough : ∀ t, 0 < t → t ≤ 1 → ∀ x, -C ≤ t * (g t).laplacian (fun y => Real.log (A t y)) x)
    (cross : ∀ t, 0 < t → t ≤ 1 → ∀ v, 0 < v → v ≤ 1 → ∀ x,
      A v x / A t x - n * (v / t) ≤
        v * ((g v).laplacian (f t) x - v / t * (g v).laplacian (f v) x)) :
    Drop f (fun t x => δ * Real.log (A t x)) q (δ * Real.log 2 - 2 * B * q) := by
  intro l r hl hr F U block D top v hv hvl x
  have lr : l ≤ r := by
    clear top
    induction block with
    | single lo hi => exact lo.trans hi
    | mix _ _ _ _ _ ih _ => exact ih
  have hv₁ := hvl.trans ((mul_le_of_le_one_left hl.le hq₁).trans (lr.trans hr))
  let W (y : X) := Real.log (A v y)
  let L (y : X) := δ * (W y + Real.log 2 + 1)
  let R (y : X) := 2 * δ * (n - v * (g v).laplacian (f v) y)
  obtain ⟨β,hβ,hF,avg⟩ := block.affine_lower (g v) (q := q) (α := 2 * δ * v)
    (L := L) (D := R) (by
      intro t lo hi
      have ht := hl.trans_le lo
      have ht₁ := hi.trans hr
      refine ⟨v / t, ⟨(div_pos hv ht).le, (div_le_iff₀ ht).mpr
        (hvl.trans (mul_le_mul_of_nonneg_left lo hq.le))⟩, hf t ht ht₁, ?_⟩
      intro y
      have log := log_ratio (pos v hv hv₁ y) (pos t ht ht₁ y)
      unfold L R W
      linarith only [mul_le_mul_of_nonneg_left log hd.le,
        mul_le_mul_of_nonneg_left (cross t ht ht₁ v hv hv₁ y) hd.le])
  have fv := hf v hv hv₁
  have hw : a.Twice W := smooth v hv hv₁
  have corr := hF.linear fv 1 (-β)
  obtain ⟨y,le,lap⟩ := maximum (g v) (corr.linear hw 1 δ) x
  rw [(g v).laplacian_linear corr hw, (g v).laplacian_linear hF fv] at lap
  have half : v * (g v).laplacian F y +
      β * (n - v * (g v).laplacian (f v) y) ≤ 1 / 2 := by
    have low : -C ≤ v * (g v).laplacian W y := rough v hv hv₁ y
    linarith only [small, mul_le_mul_of_nonneg_left hβ.2 hn,
      mul_nonpos_of_nonneg_of_nonpos hv.le lap, mul_le_mul_of_nonneg_left low hd.le]
  have improve : δ * W y ≤ U y - δ * Real.log 2 := by
    have h := avg y
    unfold L R at h
    linarith only [h, mul_le_mul_of_nonneg_left half hd.le]
  have error (z : X) : - (q * B) ≤ β * f v z ∧ β * f v z ≤ q * B := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact (mul_le_mul_of_nonneg_left (bound v hv hv₁ z) hβ.1).trans
      (mul_le_mul_of_nonneg_right hβ.2 hb)
  change F x + δ * W x ≤ _
  linarith only [le, improve, top y, (error x).2, (error y).1]

end PCF.LCMA.Averaging
