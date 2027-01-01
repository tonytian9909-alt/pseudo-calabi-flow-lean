module

public import PCF.W1pEstimate.Evolution.PressureGeometry
public import PCF.W1pEstimate.Evolution.GradientBalance
public import PCF.W1pEstimate.Evolution.LaplacianBalance
import Mathlib.Tactic.Positivity

/-! # Costs after choice of approximation scale in Theorem 4.3

The gradient and trace moments both have order m = n(p+1). The pressure
energy has order p. Only the forward trace weight depends on the scale.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Geometry.Order
open Kahler Potential

variable {n : ℕ} {g : Geometry n} (o : g.Order) {w : ℝ → ℝ}
  (σ : SmoothingScale w o.parameters.allowance)

def config : Gradient.Config n :=
  ⟨g.b, g.P₀, g.R₀, o.parameters.order, 2, g.C₁, g.dimension, g.pressure,
    o.parameters.order_large, le_rfl, g.gradient⟩

theorem config_eq : o.config.data = o.parameters.grad := rfl

theorem gain_pos : 0 < Forward.gainCost (o.lam σ) g.b n := by
  have hn := g.dimension
  unfold Forward.gainCost Forward.weightBound
  positivity

/-- The background scalar curvature term multiplies both U and V. -/
def coefficients : Coefficients :=
  g.lap.coefficients o.parameters.order (o.error σ) σ.r g.b.A g.b.B
    (Forward.gainCost (o.lam σ) g.b n)
    (Forward.sourceCost (o.lam σ) g.b g.P₀ g.R₀ n + |g.R₀| +
      Forward.scalarCost (o.lam σ) g.b n) (o.gain_pos σ)

theorem traceCost_nonneg : 0 ≤ o.traceCost σ := by
  unfold traceCost Static.Pressure.nearCost
  exact le_trans (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))

def costs : Costs where
  trace := o.traceCost σ
  M := Static.inverseTraceCost n g.b.B (o.lam σ * g.b.A)
  lap := o.coefficients σ
  C := Forward.scalarCost (o.lam σ) g.b n * g.V
  trace_nonneg := o.traceCost_nonneg σ
  M_nonneg := Static.inverseTraceCost_nonneg _ _ _
  constant := mul_nonneg (Forward.scalarCost_nonneg _ _ _) g.volume

theorem atlas_costs :
    AtlasCosts o.parameters (o.costs σ) n g.b.ric g.R₀ g.C₁ g.C₂ σ :=
  ⟨o.density_costs, le_rfl, le_rfl⟩

theorem forward_costs :
    Forward.CoefficientBounds g.b g.lap (o.costs σ).lap n g.R₀ g.P₀ o.parameters.order
      (o.error σ) σ.r g.V (o.costs σ).C :=
  ⟨g.dimension, o.parameters.order_two, rfl, rfl, le_rfl, g.reserve _ _ _, rfl, le_rfl,
    le_rfl, le_rfl⟩

end PCF.ContinuationEstimates.Pressure.Geometry.Order
