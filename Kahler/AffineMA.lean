module

public import Kahler.SmoothPotential
import Mathlib.Tactic.Linarith

/-! # One affine Monge–Ampère problem for penalties and implicit steps

The datum is a smooth real function, with no positivity constraint. The
solver refers to a fixed background and is independent of the volume unit.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential}

/-- The centred equation with a strictly positive slope. -/
def AffineMA (b : a.Potential) : Prop :=
  ∀ f : M → ℝ, a.SmoothScalar f → ∀ β : ℝ, 0 < β →
    ∃ (v : a.Potential) (ψ : M → ℝ), a.SmoothScalar ψ ∧ b.Represents v ψ ∧
      ∀ x, b.ratio v x = β * (ψ x - f x)

/-- The implicit step uses the old potential as centre, with slope `1/s`. -/
theorem AffineMA.implicit_step_smooth {φ : M → ℝ} {s : ℝ}
    (solve : b.AffineMA) (hb : b.Smooth)
    (h : b.Represents u φ) (hf : a.SmoothScalar φ) (hs : 0 < s) :
    ∃ k : a.Potential, k.Smooth ∧ k.Represents u (fun x => -s * b.ratio k x) := by
  obtain ⟨v, ψ, hp, rep, eq⟩ := solve φ hf s⁻¹ (inv_pos.mpr hs)
  refine ⟨v, hb.of_represents rep hp, fun i y hy => ?_⟩
  dsimp only
  rw [eq, neg_mul, mul_inv_cancel_left₀ hs.ne']
  linarith only [rep i y hy, h i y hy]

theorem AffineMA.implicit_step (solve : b.AffineMA) (hb : b.Smooth) {φ : M → ℝ}
    (h : b.Represents u φ) (hf : a.SmoothScalar φ) {t : ℝ} (ht : 0 < t) :
    ∃ v : a.Potential, v.Represents u (fun x => -t * b.ratio v x) := by
  obtain ⟨v, _, step⟩ := solve.implicit_step_smooth hb h hf ht
  exact ⟨v, step⟩

end Kahler.ComplexCover.Potential
