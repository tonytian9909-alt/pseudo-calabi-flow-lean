module

public import PCF.W1pEstimate.Evolution.CoverPath
public import PCF.W1pEstimate.Evolution.PressureWindow
public import PCF.W1pEstimate.Static.CoverBounds
public import PCF.W1pEstimate.Static.CoverTransfer
import Mathlib.Tactic.Linarith

/-! # Pressure estimates in the moving and background metrics

On a translated window the density test controls the order p moment
of the squared moving gradient. The static comparison at order p − 1
uses precisely that moment. Both estimates retain their volume factors.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler MeasureTheory Set

variable {s L ε q t : ℝ} {w : ℝ → ℝ}

/-- Remove the elapsed-time weight before taking any lower power of
the gradient. The field g is the square of the gradient length. -/
theorem Tests.interior_moment {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {b : Parameters} {k : Costs} {r : ℝ}
    {a : ℝ → Slice X} {P u : ℝ → X → ℝ}
    (h : Tests b k w r s L a P u) (hw : Modulus w) (hr : 0 < r) (hw' : w r ≤ b.allowance)
    (hf : ∀ j ∈ Ioo s (s+L), ∀ x, |(a j).F x| ≤ b.B)
    (near : ∀ j ∈ Ioo s (s+L), Near w b.allowance (P j))
    (he : 0 < ε) (ht : t ∈ Ico (s+ε) (s+L)) :
    moment (a t).μ b.p (a t).g ≤ k.gradientBound b w r L / ε^b.γ := by
  have hj : t ∈ Ioo s (s+L) := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  rw [le_div_iff₀ (Real.rpow_pos_of_pos he _), mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow he.le (by linarith [ht.1] : ε ≤ t-s) b.γ_pos.le)
    (moment_nonneg _ _ (a t).g_nonneg)).trans (h.gradient_bound hw hr hw' hf near t hj)

/-- Fix the order before selecting any approximation scale. -/
theorem Geometry.exists_cover_order {n : ℕ} (g : Geometry n) (q : ℝ) :
    ∃ o : g.Order, Static.traceOrder n q + 1 ≤ o.p := by
  obtain ⟨o, ho⟩ := g.exists_order (2 * (Static.traceOrder n q + 1))
  exact ⟨o, (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp ho⟩

namespace Geometry.Order
open Static

variable {n : ℕ} {g : Geometry n}

/-- A common bound for both metrics. V₀ is the background volume.
The static trace estimate needs a positive upper bound for the moving
volume, hence the use of max 1 V only in that estimate. -/
def coverBound (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (V₀ L ε q : ℝ) (order : traceOrder n q + 1 ≤ o.p) : ℝ :=
  let hp := lt_of_lt_of_le (traceOrder_bounds n q).1 (le_sub_iff_add_le.mpr order)
  let k := Trace.parameters hp g.b.curvature g.dimension
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 g.V)) g.b.A g.b.B
  let Z := (o.costs σ).gradientBound o.parameters σ.W σ.r L / ε^o.parameters.γ
  max ((o.costs σ).interior o.parameters σ.W σ.r L ε q) (k.sobolevCost V₀ g.b.B q Z)

variable {κ M T : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [Fintype κ] {a : ComplexCover (Fin n) κ M} {b : a.Potential} {c : CoverPath b}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P u v : ℝ → M → ℝ} {val : T → M → ℝ} {d : T → ℝ}
  {o : g.Order} {σ : SmoothingScale w o.parameters.allowance}

/-- Only the slice at t is used for metric comparison. The pressure
hypothesis uses the original modulus throughout the open window. -/
theorem Charts.cover_sobolev
    (h : Charts o σ (c.pressureSlice ν) P u v val d κ κ (Fin n → ℂ) ν (b.volume ν) s L)
    (part : a.Partition) (sm : σ.Smooths val d)
    (hf : ∀ j ∈ Ioo s (s+L), ∀ x, |c.F j x| ≤ g.b.B)
    (near : ∀ j ∈ Ioo s (s+L), Near w o.parameters.allowance (P j))
    (hq : 0 < q) (order : traceOrder n q + 1 ≤ o.p)
    (he : 0 < ε) (ht : t ∈ Ico (s+ε) (s+L))
    (ha : ∀ x, |c.φ t x| ≤ g.b.A)
    (hr : ∀ x i j, -g.b.R ≤ (b.frame (c.u t) x).R i j) :
    Kahler.sobolev ((c.u t).volume ν) q (c.F t) ((c.u t).length (c.F t)) ≤
      o.coverBound σ ((b.volume ν).real univ) L ε q order ∧
    Kahler.sobolev (b.volume ν) q (c.F t) (b.length (c.F t)) ≤
      o.coverBound σ ((b.volume ν).real univ) L ε q order := by
  let := b.volume_finite ν
  have hj : t ∈ Ioo s (s+L) := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  have hn (j) (hj : j ∈ Ioo s (s+L)) := σ.near (near j hj)
  have test := h.tests sm hf hn
  let z := c.slice ν t
  rw [CoverPath.F, length_density, length_density_fixed]
  constructor
  · exact (test.sobolev σ.mod σ.pos σ.small hf hn he hq (traceOrder_moment order) t ht
      z.contGradF z.gradF_nonneg rfl).trans (le_max_left _ _)
  · have hm := test.interior_moment σ.mod σ.pos σ.small hf hn he ht
    have hz := (moment_sq (μ := z.μ) (p := o.p) z.gradF_nonneg).symm.le.trans hm
    exact (MetricSlice.compare_cover (c.represents t) part ν hq order g.b.curvature g.dimension
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 g.V)) g.b.density ha hr (hf t hj)
      ((test.window.volume t hj).trans (le_max_right _ _)) hz).trans (le_max_right _ _)

end Geometry.Order
end PCF.ContinuationEstimates.Pressure
