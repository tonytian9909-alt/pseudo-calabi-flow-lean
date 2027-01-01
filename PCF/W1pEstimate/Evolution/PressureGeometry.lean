module

public import PCF.W1pEstimate.Evolution.PressureAtlas
public import PCF.W1pEstimate.Static.WeightedComparison
import Mathlib.Tactic.Linarith

/-! # Geometric choices before smoothing in the pressure branch

The potential and pressure bounds must hold uniformly on the window.
The two charts use the same complex dimension n. C₁ bounds the numerator
of the background gradient estimate in both frames, C₂ the Hessian cost.
No modulus, approximation or smoothing radius enters the order or K.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler Static.Potential

structure Geometry (n : ℕ) where
  b : GradientWeight
  P₀ : ℝ
  R₀ : ℝ
  V : ℝ
  C₁ : ℝ
  C₂ : ℝ
  dimension : 0 < n
  pressure : 0 ≤ P₀
  volume : 0 ≤ V
  gradient : 0 ≤ C₁
  hessian : 0 ≤ C₂

namespace Geometry
variable {n : ℕ} (g : Geometry n)

def poisson := max |g.R₀| g.b.ric

theorem poisson_nonneg : 0 ≤ g.poisson := g.b.ricci.trans (le_max_right _ _)

def lap : Potential.TraceData := .of_bounds g.b g.b.R g.gradient g.poisson_nonneg

theorem reserve (m S r : ℝ) : 2*g.b.A+2*g.b.B*g.b.ric+g.b.R ≤ g.lap.lam m S r/2 :=
  Potential.TraceData.pointwise_reserve g.b g.b.R g.gradient g.poisson_nonneg m S r

include g in
theorem dim : 1 ≤ (n : ℝ) := by exact_mod_cast g.dimension

/-- The shift in the gradient estimate may be taken equal to 2.
It is independent of the exponential pressure weight. -/
def grad (m : ℝ) : Potential.GradientData :=
  .of_sources g.b g.P₀ g.R₀ n m 2 g.C₁ g.pressure g.dim le_rfl g.gradient

structure Order (g : Geometry n) where
  p : ℝ
  δ : ℝ
  large : 2 ≤ p
  good : Good g.b.B p δ
  gradient : 1/(2*((n:ℝ)*(p+1)-1)) ≤ g.b.δ/2

theorem exists_order (q : ℝ) : ∃ o : g.Order, q ≤ 2*o.p := by
  obtain ⟨p, δ, hp, hq, good, h⟩ := choose_for_gradient g.b.B q g.dim g.b.δ_pos
  exact ⟨⟨p, δ, hp, good, h⟩, hq⟩

namespace Order
variable {g} (o : g.Order)

/-- The mixed pressure contraction annihilates the pressure differential.
Its extra cost D can be set to zero before the pressure test is chosen. -/
def parameters : Parameters where
  n := n
  B := g.b.B
  p := o.p
  δ := o.δ
  V := g.V
  curvature := g.poisson
  bochner := DensityChart.cost o.δ g.b.B g.b.ric g.R₀
  contraction := Slice.contractionCost o.p o.δ g.b.B g.poisson n
  density := Static.Pressure.densityCost n o.p
  D := 0
  grad := g.grad (n*(o.p+1))
  lap := g.lap
  volume := g.volume
  dimension := g.dim
  nonneg := g.b.density
  large := o.large
  good := o.good
  contractions := Slice.contractionCost_nonneg o.large
  density_nonneg := (by norm_num : (0:ℝ) ≤ 3).trans
    (Static.Pressure.densityCost_spec o.large le_rfl).lower
  error := le_rfl
  grad_order := o.gradient

theorem density_costs : DensityChart.Costs o.parameters n g.b.ric g.R₀ :=
  ⟨g.b.ricci, le_rfl, le_rfl, le_rfl⟩

variable {w : ℝ → ℝ} (σ : SmoothingScale w o.parameters.allowance)

def error := o.parameters.allowance + σ.W σ.r

def lam := g.lap.lam o.parameters.order (o.error σ) σ.r

theorem lam_pos : 0 < o.lam σ :=
  g.lap.lam_pos o.parameters.order_large
    (add_nonneg o.parameters.allowance_pos.le (σ.mod.nonneg _ σ.pos.le)) _

/-- Cost of the trace term only. The density moment coefficient has
already been fixed in parameters. -/
def traceCost := Static.Pressure.nearCost o.p o.parameters.K
  (Static.Pressure.tolerance o.parameters.K 0 + σ.W σ.r)
  g.b.ric g.poisson ((g.C₁/σ.r)^2) (g.C₂/σ.r^2)

/-- Derive the pointwise comparison in Tests from the weighted trace
representative. The inverse trace in the energy is shifted by one. -/
theorem comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t u R : ℝ} (c : Potential.TimeChart n E t g.R₀)
    (ha : |(c.s.phi c.s.x).re| ≤ g.b.A) (hf : |(c.s.F c.s.x).re| ≤ g.b.B)
    (ht : R = 1 + Wedge.trace c.s.w)
    (hu : u = Potential.Forward.test c.s (o.lam σ) c.u t) :
    R ≤ Static.inverseTraceCost n g.b.B (o.lam σ * g.b.A) * (u ^ (n:ℝ) + 1) := by
  rw [ht, hu, Potential.Forward.test, Potential.Forward.weight_at _ _ c.at_u,
    c.s.forwardAt_eq c.at_u]
  apply Static.inverse_trace_weighted c.s.pos (c.s.density_prod.symm.trans c.s.density_exp)
    hf (mul_nonneg (o.lam_pos σ).le g.b.potential)
  unfold Potential.Forward.H
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (o.lam_pos σ).le,
    sq_nonneg (c.s.phi c.s.x).re, sq_nonneg (c.s.F c.s.x).re]

end Order
end Geometry
end PCF.ContinuationEstimates.Pressure
