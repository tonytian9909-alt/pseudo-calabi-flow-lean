module

public import Kahler.FormPotential
import Kahler.GramLinear

/-! # Perturbing a Kähler form by a global potential

The original local primitives can be kept on their own domains, even
when there is no potential defined on a whole coordinate chart.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- A global potential adds its restriction to each local primitive.
Neither positivity nor a finite atlas is needed for this step. -/
theorem LocalGram.addHessian {T : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (h : a.LocalGram T) {u : X → ℝ} (su : a.SmoothScalar u) :
    a.LocalGram (fun i y => T i y + a.hessian u i y) := by
  intro i y hy
  obtain ⟨U, f, op, mem, sub, df, eq⟩ := h i y hy
  refine ⟨U, f + u ∘ a.e i, op, mem, sub, df.add ((su i).mono sub), ?_⟩
  intro z hz
  have add : complexify (f + u ∘ a.e i) = complexify f + complexify (u ∘ a.e i) := by
    funext w
    exact Complex.ofReal_add _ _
  have p := (smooth_complexify df).contDiffAt (op.mem_nhds hz)
  have q := (smooth_complexify (su i)).contDiffAt ((a.e i).open_source.mem_nhds (sub hz))
  rw [add, gram_add ComplexCoordinates.X Y (p.of_le (by simp)) (q.of_le (by simp)), eq hz]
  rfl

namespace Form

def add (G H : a.Form) : a.Form where
  coeff i := G.coeff i + H.coeff i
  cont i := (G.cont i).add (H.cont i)
  herm i y hy := (G.herm i y hy).add (H.herm i y hy)
  change hi hj := by
    rw [Pi.add_apply, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, G.change hi hj, H.change hi hj]

/-- The change of frame law is inherited from the scalar Hessian. -/
def addHessian (G : a.Form) {u : X → ℝ} (su : a.SmoothScalar u) : a.Form :=
  G.add (hess u (fun i => (su i).of_le (by simp)))

theorem LocallyKahler.addHessian {G : a.Form} (h : G.LocallyKahler) {u : X → ℝ}
    (su : a.SmoothScalar u)
    (pos : ∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian u i y).PosDef) :
    (G.addHessian su).LocallyKahler :=
  ⟨pos, h.primitive.addHessian su⟩

end Form
end Kahler.ComplexCover
