module

public import PCF.Equation.MetricPath
import Kahler.PerturbedForm
import Kahler.JointHessian

/-! # The family of metrics induced by a curvature path

The finite atlas is only used to read off positivity and regularity.
The forms, their exact differences and the coefficient comparisons
are all on the original cover.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator

variable {X κ : Type*} [MetricSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G H K : a.Form} {φ : X → ℝ}

/-- Only values on chart sources are intrinsic. -/
theorem HasMetric.coeff_eq (p : HasMetric G H φ) (q : HasMetric G K φ)
    (i : κ) (y : Fin n → ℂ) (hy : y ∈ (a.e i).source) :
    H.coeff i y = K.coeff i y :=
  (p i y hy).symm.trans (q i y hy)

theorem HasMetric.exact (p : HasMetric G H φ) (sm : a.SmoothScalar φ) :
    Nonempty (H.diff G).DeRhamPrimitive := by
  apply ComplexCover.Form.deRham_of_hessian sm
  intro i y hy
  change a.hessian φ i y = H.coeff i y - G.coeff i y
  rw [← p i y hy, add_comm, add_sub_cancel_right]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {h : G.LocallyKahler} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {U : ℝ → X → ℝ} {I : Set ℝ}

/-- The scalar path induces a smooth family in the background class.
No time normalization or regularity of the parameter set is needed. -/
theorem CurvaturePath.induced
    (bg : ∀ i, ContDiffOn ℝ ∞ (G.coeff i) (a.e i).source)
    (sol : CurvaturePath h.potential ν U I) :
    ∃ g : ℝ → a.Form, MetricPath G g I ∧ ∀ t ∈ I, HasMetric G (g t) (U t) := by
  classical
  have reg := h.compatible.joint (u := U) le_rfl sol.smooth
  have sm (t) (ht : t ∈ I) : a.SmoothScalar (U t) :=
    ComplexCover.regular_slice (u := U) reg ht
  let g (t : ℝ) := if ht : t ∈ I then G.addHessian (sm t ht) else G
  have val (t) (ht : t ∈ I) : g t = G.addHessian (sm t ht) := dite_eq_left ht
  have eq (t) (ht : t ∈ I) : HasMetric G (g t) (U t) := by
    rw [val t ht]
    exact fun _ _ _ => rfl
  refine ⟨g, ⟨?_, fun t ht => (eq t ht).exact (sm t ht), ?_⟩, eq⟩
  · intro t ht
    obtain ⟨_, _, e⟩ := sol.equation t ht
    rw [val t ht]
    exact h.addHessian (sm t ht) fun _ _ hy => h.positive_of_represented e.represented hy
  · intro i
    have base : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => G.coeff i z.2)
        (I ×ˢ (a.e i).source) := (bg i).comp contDiffOn_snd fun _ hz => hz.2
    exact (base.add (ComplexCover.joint_hessian (U := U) reg i)).congr
      fun z hz => (eq z.1 hz.1 i z.2 hz.2).symm

end PCF.Flow
