module

public import PCF.W1pEstimate.MetricFamily
public import PCF.W1pEstimate.Static.CoverMetric

/-! # A fixed complex cover for the metric comparison

The family may be indexed by arbitrary states. Its scalar
potentials are the same on every chart. A single Haar measure fixes the
volume convention for the background and all moving metrics. The two
gradient orders are determined before imposing a density bound.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Static

variable {M H κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}

/-- A family of representatives of one Kähler class. -/
structure CoverFamily (a : ComplexCover (Fin n) κ M) (H : Type*) where
  b : a.Potential
  u : H → a.Potential
  φ : H → M → ℝ
  represents : ∀ h, b.Represents (u h) (φ h)

namespace CoverFamily

variable (c : CoverFamily a H)

def frame (h : H) := c.b.frame (c.u h)
def F (h : H) := c.b.ratio (c.u h)

theorem density (h : H) (x : M) : densityAt (c.frame h x) = c.F h x :=
  densityAt_frame c.b (c.u h) x

/-- Only the density is needed for the comparison. -/
def equation (P : H → M → ℝ) (sol : (ℝ → H) → Set ℝ → Prop) : Equation H M :=
  ⟨n, c.F, P, sol⟩

def PotentialBound : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, ∀ h, (∀ x, |c.F h x| ≤ B) → ∀ x, |c.φ h x| ≤ A

def LowerBound (K : ℝ) : Prop :=
  ∀ h x i j, -K ≤ (c.frame h x).R i j

variable [MeasurableSpace M] [BorelSpace M] [Fintype κ]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def moving (h : H) := (c.u h).volume ν

def grad (r : ℝ) (h : H) :=
  moment (c.moving ν h) r (fun x => Trace.gradientAt (c.frame h x)) ^ r⁻¹

def background (q : ℝ) (h : H) :=
  sobolev (c.b.volume ν) q (c.F h) (fun x => fixedGradientAt (c.frame h x))

theorem grad_nonneg (r : ℝ) (h : H) : 0 ≤ c.grad ν r h :=
  Real.rpow_nonneg (moment_nonneg _ _ (fun _ => Real.sqrt_nonneg _)) _

theorem grad_pow {r : ℝ} (hr : 0 < r) (h : H) :
    c.grad ν r h ^ r = moment (c.moving ν h) r (fun x => Trace.gradientAt (c.frame h x)) :=
  Real.rpow_inv_rpow (moment_nonneg _ _ (fun _ => Real.sqrt_nonneg _)) hr.ne'

variable {q α : ℝ} (hq : 2 * (n : ℝ) < q) (ha : 0 < α) (hl : α < 1)
  (potential : ℝ → H → ℝ)

/-- The potential norm and Hölder order are carried through for the
external estimate. Neither enters the choice of the two gradient orders. -/
def norms : Norms H n where
  p := 2 * (traceOrder n q + 1)
  q := q
  α := α
  p_gt := by linarith only [(traceOrder_bounds n q).1]
  q_gt := hq
  α_pos := ha
  α_lt := hl
  grad := c.grad ν
  background := c.background ν
  potential := potential

variable (P : H → M → ℝ) (sol : (ℝ → H) → Set ℝ → Prop)
  [CompactSpace M] (w : a.Partition) {K : ℝ}

include w in
theorem metricFamily (hn : 0 < n) (hk : 0 ≤ K) (hr : c.LowerBound K)
    (bound : c.PotentialBound) :
    MetricFamily (c.equation P sol) (c.norms ν hq ha hl potential)
      (c.b.volume ν) (c.moving ν) c.frame := by
  obtain ⟨hp, h₁, h₂⟩ := traceOrder_bounds n q
  refine ⟨hn, c.density, fun _ => rfl, traceOrder n q, K, hp, hk, h₁, h₂, le_rfl, ?_⟩
  intro B hb
  obtain ⟨A, hA⟩ := bound B hb
  exact ⟨A, fun h hf => MetricSlice.of_cover (c.represents h) w ν _ (hA h hf) (hr h)⟩

include w in
theorem comparison (hn : 0 < n) (hk : 0 ≤ K) (hr : c.LowerBound K)
    (bound : c.PotentialBound) :
    Comparison (c.equation P sol) (c.norms ν hq ha hl potential) := by
  let := c.b.volume_finite ν
  let t := c.norms ν hq ha hl potential
  exact Comparison.of_potentials (c.metricFamily ν hq ha hl potential P sol w hn hk hr bound)
    (c.grad_nonneg ν t.p) (c.grad_pow ν (zero_lt_one.trans t.p_gt))

end CoverFamily
end PCF.ContinuationEstimates
