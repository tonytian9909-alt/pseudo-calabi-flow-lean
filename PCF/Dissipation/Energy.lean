module

public import PCF.C0Estimate.MomentDerivative
public import PCF.Convergence.ScalarRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Construction of the auxiliary energy

Lemma 6.3. Constructing the auxiliary energy in (6.17)–(6.18). -/

@[expose] public section
noncomputable section
namespace PCF.Flow
open Set

variable {H X : Type*} {m : Model H X} {b : ℝ}

def Model.gap (m : Model H X) (h : H) :=
  -m.mean (fun x => m.potential h x * Real.exp (m.F h x))

/-- First variation on compact subintervals of the solution domain. -/
def Variation (m : Model H X) (f df : H → ℝ) : Prop :=
  ∀ φ I, m.Solution φ I → ∀ s t, Icc s t ⊆ I →
    ContinuousOn (f ∘ φ) (Icc s t) ∧
      ∀ r ∈ Ioo s t, HasDerivAt (f ∘ φ) (df (φ r)) r

/-- Chen–Zheng, in the normalization of Tian–Zheng (6.5).
The geometric interpretation of diss as a Dirichlet integral is separate. -/
def External.EnergyDissipation (m : Model H X) (diss : H → ℝ) : Prop :=
  Variation m m.mabuchi (fun h => -diss h)

/-- Quantities integrated against the moving volume. gap is I − J on E = 0.
The mixed gradient term is the first variation of the gap. -/
structure EnergyInputs (m : Model H X) (b : ℝ) where
  bpos : 0 < b
  diss : H → ℝ
  mixed : H → ℝ
  grad : H → ℝ
  diss_nonneg : ∀ h, 0 ≤ diss h
  cauchy : ∀ h, (mixed h)^2 ≤ grad h * diss h
  grad_nonneg : ∀ h, 0 ≤ grad h
  grad_le : ∀ h, grad h ≤ (m.n + 1 : ℝ) * m.gap h
  compareJ : ∀ h, m.mean (m.potential h) ≤ m.n * m.gap h
  compareGap : ∀ h, m.gap h ≤ m.n * m.mean (m.potential h)
  chen : ∀ h, |m.mabuchi h - m.entropy h| ≤ b * (1 + m.mean (m.potential h))
  dissipation : External.EnergyDissipation m diss
  gapVariation : Variation m m.gap mixed

export PCF.Estimates (complete_square)

namespace Model
variable (m : Model H X)

def coef (b : ℝ) : ℝ := (b + 1) * m.n
def aux (b : ℝ) (h : H) : ℝ := m.mabuchi h + m.coef b * m.gap h + (b + 1)
def energyBound (b : ℝ) : ℝ :=
  max (2 * b + 1 + m.coef b * m.n) (m.coef b ^ 2 / 4 * (m.n + 1 : ℝ) * m.n)

end Model

namespace EnergyInputs
variable (g : EnergyInputs m b)
include g

theorem coef_nonneg : 0 ≤ m.coef b :=
  mul_nonneg (by linarith [g.bpos]) (Nat.cast_nonneg _)

theorem bound_ge : b ≤ m.energyBound b := by
  apply le_trans _ (le_max_left _ _)
  linarith only [g.bpos, mul_nonneg g.coef_nonneg (Nat.cast_nonneg m.n (α := ℝ))]

theorem aux_lower (h : H) : 1 + m.S h ≤ m.aux b h := by
  unfold Model.aux Model.coef Model.S
  linarith only [(abs_le.mp (g.chen h)).1,
    mul_le_mul_of_nonneg_left (g.compareJ h) (show 0 ≤ b + 1 by linarith [g.bpos])]

variable [TopologicalSpace X] {p : ℝ} (a : MomentInputs m b p)
include a

theorem aux_upper (h : H) : m.aux b h ≤ m.energyBound b * (1 + m.S h) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg zero_le_one (a.lower h)))
  have hn := mul_nonneg g.coef_nonneg (Nat.cast_nonneg m.n (α := ℝ))
  have he := a.entropy_nonneg h
  unfold Model.aux Model.S
  linarith only [(abs_le.mp (g.chen h)).2, mul_le_mul_of_nonneg_left (g.compareGap h)
    g.coef_nonneg, hn, mul_nonneg hn he, mul_nonneg g.bpos.le he,
    mul_nonneg g.bpos.le (a.jNonneg h), a.jNonneg h, g.bpos]

theorem derivative_le (h : H) :
    -g.diss h + m.coef b * g.mixed h ≤ m.energyBound b * m.aux b h := by
  have hj : m.mean (m.potential h) ≤ m.aux b h := by
    have hl := g.aux_lower h
    unfold Model.S at hl
    linarith only [hl, a.entropy_nonneg h]
  have hn : (0 : ℝ) ≤ m.n := Nat.cast_nonneg _
  apply (complete_square _ (g.grad_nonneg h) (g.diss_nonneg h) (g.cauchy h)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    ((a.jNonneg h).trans hj))
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((g.grad_le h).trans
    (mul_le_mul_of_nonneg_left ((g.compareGap h).trans (mul_le_mul_of_nonneg_left hj hn))
      (by positivity))) (by positivity)

theorem growth : ∀ φ I, m.Solution φ I → ∀ s t, Icc s t ⊆ I →
    ContinuousOn (m.aux b ∘ φ) (Icc s t) ∧ ∀ r ∈ Ioo s t,
      ∃ d, HasDerivAt (m.aux b ∘ φ) d r ∧ d ≤ m.energyBound b * m.aux b (φ r) := by
  intro φ I sol s t hi
  obtain ⟨hc, dm⟩ := g.dissipation φ I sol s t hi
  obtain ⟨hk, dg⟩ := g.gapVariation φ I sol s t hi
  refine ⟨(hc.add (continuousOn_const.mul hk)).add continuousOn_const, ?_⟩
  intro r hr
  exact ⟨_, ((dm r hr).add ((dg r hr).const_mul (m.coef b))).add_const (b + 1),
    g.derivative_le a _⟩

/-- Keep the weight order independent of the growth constant of Lemma 6.3. -/
def momentEstimates : MomentEstimates m p where
  order := a.order
  Y := m.aux b
  C := m.energyBound b
  cpos := g.bpos.trans_le g.bound_ge
  lower := a.lower
  compare h := ⟨g.aux_lower h, g.aux_upper a h⟩
  growth := g.growth a
  differential := a.differential
  unweight := by
    intro h
    exact (a.unweight h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right g.bound_ge _)
        (mul_nonneg (zero_le_one.trans a.order.le) m.positive.le))) (a.weightPos h).le)

/-- The waiting-time estimate is used after taking p = 2. -/
def toEstimates (a : MomentInputs m b) (w : Waiting m) : Estimates m where
  toMomentEstimates := g.momentEstimates a
  waiting := w

end EnergyInputs
end PCF.Flow
