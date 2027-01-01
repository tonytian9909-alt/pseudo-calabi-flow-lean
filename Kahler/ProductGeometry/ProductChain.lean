module

public import Kahler.ChainDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-! # Upper distance bound on the product of a chain space with a line

Lift each edge using the same vertical slope per unit of chain length.
This makes the lifted lengths additive, including for zero-length edges.
-/

@[expose] public section
namespace Kahler.Chain
open scoped ENNReal

private theorem sqrt_scaled {r : ℝ} (hr : 0 ≤ r) (l a : ℝ) :
    Real.sqrt ((l*r)^2 + (a*r)^2) = Real.sqrt (l^2 + a^2) * r := by
  rw [mul_pow, mul_pow, ← add_mul, Real.sqrt_mul (add_nonneg (sq_nonneg l) (sq_nonneg a)),
    Real.sqrt_sq hr]

variable {X : Type*} {step : X → X → ℝ → Prop} {l : ℝ}
  (D : X × ℝ → X × ℝ → ℝ≥0∞)
  (sym : ∀ p q, D p q = D q p)
  (tri : ∀ p q r, D p r ≤ D p q + D q r)
  (edge : ∀ x y r, 0 ≤ r → step x y r → ∀ s t,
    D (x,s) (y,t) ≤ ENNReal.ofReal (Real.sqrt ((l*r)^2 + (t-s)^2)))
  (vert : ∀ x s t, D (x,s) (x,t) ≤ ENNReal.ofReal |t-s|)
  {x y : X} {r : ℝ}

include sym tri edge vert

private theorem lift_slope (p : Chain step x y r) (s a : ℝ) :
    D (x,s) (y,s+a*r) ≤ ENNReal.ofReal (Real.sqrt (l^2 + a^2) * r) := by
  induction p generalizing s a with
  | refl x => simpa using vert x s s
  | @edge x y r hr e =>
    simpa only [add_sub_cancel_left, sqrt_scaled hr] using edge x y r hr e s (s + a*r)
  | @reverse x y r _ ih =>
    rw [sym]
    simpa only [neg_mul, add_neg_cancel_right, neg_sq] using ih (s + a*r) (-a)
  | @append x y z r u p q ih jh =>
    rw [mul_add a, ← add_assoc, mul_add, ENNReal.ofReal_add
      (mul_nonneg (Real.sqrt_nonneg _) p.nonneg) (mul_nonneg (Real.sqrt_nonneg _) q.nonneg)]
    exact (tri _ _ _).trans (add_le_add (ih s a) (jh (s + a*r) a))

/-- Lift a finite chain to any prescribed pair of heights. A chain of
length zero can move horizontally for free before the vertical segment. -/
theorem product_bound (p : Chain step x y r) (s t : ℝ) :
    D (x,s) (y,t) ≤ ENNReal.ofReal (Real.sqrt ((l*r)^2 + (t-s)^2)) := by
  by_cases hr : r = 0
  · subst r
    have h : D (x,s) (y,s) ≤ 0 := by
      simpa using lift_slope D sym tri edge vert p s 0
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
      using (tri (x,s) (y,s) (y,t)).trans (add_le_add h (vert y s t))
  have h := lift_slope D sym tri edge vert p s ((t-s)/r)
  rwa [← sqrt_scaled p.nonneg, div_mul_cancel₀ _ hr, add_sub_cancel] at h

/-- Pass to the infimum by continuity, without choosing a minimizing chain. -/
theorem product_distance_le (link : Linked step) (x y : X) (s t : ℝ) :
    D (x,s) (y,t) ≤ ENNReal.ofReal (Real.sqrt ((l * distance step x y)^2 + (t-s)^2)) := by
  have cont : Continuous (fun r : ℝ =>
      ENNReal.ofReal (Real.sqrt ((l*r)^2 + (t-s)^2))) :=
    ENNReal.continuous_ofReal.comp
      ((((continuous_const.mul continuous_id).pow 2).add continuous_const).sqrt)
  exact closure_minimal
    (fun _ p => product_bound D sym tri edge vert p s t)
    (isClosed_le (continuous_const (y := D (x,s) (y,t))) cont)
    ((link.isGLB x y).mem_closure (link x y))

end Kahler.Chain
