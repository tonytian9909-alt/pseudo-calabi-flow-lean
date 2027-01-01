module

public import Kahler.InteriorOscillation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kahler.CoverShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A positive sublevel fraction from a relative maximum estimate

The barrier G is divided by 4C₀, so its value at q and its scaled
Laplacian are at most 1/4. The maximum estimate need only apply on
the positive set of a test function with support inside B.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X}

def RelativeMaximum (g : a.Potential) (μ : Measure X) (ρ : X → ℝ)
    (B : Set X) (r δ C θ : ℝ) : Prop :=
  ∀ w, a.Twice w → closure (B ∩ {y | 0 < w y}) ⊆ B →
    (∀ y ∈ B, 0 < w y → -(5/4) ≤ r * (ρ y * g.laplacian w y)) →
    μ.real (B ∩ {y | 0 < w y}) / μ.real B ≤ δ →
      ∀ q ∈ B, w q ≤ C * (μ.real (B ∩ {y | 0 < w y}) / μ.real B) ^ θ

def LocalBarrier (g : a.Potential) (ρ : X → ℝ) (B : Set X) (r : ℝ) (q : X) : Prop :=
  ∃ G, a.Twice G ∧ G q ≤ 1/4 ∧ closure (B ∩ {y | G y < 1}) ⊆ B ∧
    ∀ y ∈ B, 0 ≤ G y ∧ r * (ρ y * g.laplacian G y) ≤ 1/4

variable {g : a.Potential} {μ : Measure X} [IsFiniteMeasure μ] {ρ : X → ℝ}
  {B : Set X} {r b δ C θ : ℝ} {v : X → ℝ} {q : X}

theorem RelativeMaximum.fraction (test : g.RelativeMaximum μ ρ B r δ C θ)
    (hB : 0 < μ.real B) (hb : b ≤ δ) (hc : 0 ≤ C) (ht : 0 < θ)
    (small : C * b ^ θ < 1/2) (hq : q ∈ B) (barrier : g.LocalBarrier ρ B r q)
    (hv : a.Twice v) (pos : ∀ y ∈ B, 0 < v y)
    (op : ∀ y ∈ B, r * (ρ y * g.laplacian v y) ≤ v y) :
    b * μ.real B ≤ μ.real (B ∩ {y | v y ≤ 4 * v q}) := by
  obtain ⟨G,hg,center,inside,upper⟩ := barrier
  let k := (4 * v q)⁻¹
  have hqv := pos q hq
  have hk : 0 < k := by unfold k; positivity
  let z := fun y => -k * v y + -1 * G y
  let w := fun y => z y - (-1)
  have hz : a.Twice z := hv.linear hg _ _
  have hw : a.Twice w := fun i => (hz i).sub contDiffOn_const
  have value : 1/2 ≤ w q := by
    have e : k * (4 * v q) = 1 := inv_mul_cancel₀ (by positivity)
    unfold w z
    linarith only [center,e]
  have side (y) (hy : y ∈ B) (p : 0 < w y) : G y < 1 ∧ k * v y ≤ 1 := by
    unfold w z at p
    constructor <;> linarith only [p,(upper y hy).1, mul_pos hk (pos y hy)]
  have support : closure (B ∩ {y | 0 < w y}) ⊆ B := by
    apply Subset.trans (closure_mono _) inside
    exact fun y hy => ⟨hy.1,(side y hy.1 hy.2).1⟩
  have sub : B ∩ {y | 0 < w y} ⊆ B ∩ {y | v y ≤ 4 * v q} := by
    intro y hy
    have le := (side y hy.1 hy.2).2
    unfold k at le
    rw [inv_mul_le_iff₀ (by positivity), mul_one] at le
    exact ⟨hy.1,le⟩
  have lap (y) (hy : y ∈ B) (p : 0 < w y) : -(5/4) ≤ r * (ρ y * g.laplacian w y) := by
    rw [show g.laplacian w = g.laplacian z from g.laplacian_sub_const _ z]
    unfold z
    rw [g.laplacian_linear hv hg]
    linarith only [mul_le_mul_of_nonneg_left (op y hy) hk.le, (side y hy p).2, (upper y hy).2]
  refine le_trans ?_ (measureReal_mono sub)
  by_contra! fail
  have low := (div_lt_iff₀ hB).mpr fail
  exact small.not_ge (value.trans ((test w hw support lap (low.le.trans hb) q hq).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg measureReal_nonneg hB.le) low.le ht.le) hc)))

end Kahler.ComplexCover.Potential
