module

public import Kahler.ActionInCharts
public import Kahler.ChartDerivativePair
public import Kahler.InverseJetFamily
public import Kahler.MetricSmoothField

/-! # Local little Hölder regularity under changes of coordinates

The unknown `w` is an inverse pullback. No parameter derivative of `w`
is taken. Its spatial two-jet at the moving point is a smooth function
of the original jet at a fixed point and the inverse coordinate jet.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter Function Little
open scoped ContDiff Topology Matrix.Norms.Operator

variable {I κ M P E F : Type*} [Fintype I] [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ M} {ι : E →L[ℝ] F} {r : Realization M F}
  {σ : P → M ≃ₜ M} {p : P} {i j : κ} {D : Set (I → ℂ)} [CompactSpace ↥D]

local notation "fwd" => actionInChart a σ i j
local notation "back" => actionInChart a (fun b => Homeomorph.symm (σ b)) j i

omit [CompactSpace M] in
theorem SmoothAction.field {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (reg : a.SmoothAction (fun b => σ b)) (r : Realization M F)
    (sub : D ⊆ (a.e i).source) (img : ∀ x ∈ D, σ p (a.e i x) ∈ (a.e j).target)
    {f : (I → ℂ) → B} (hf : ∀ x ∈ (a.e j).source, ContDiffAt ℝ ∞ f x) :
    SmoothFamilyAt r.β (fun b (z : D) => f (fwd b z)) p := by
  apply smoothAt_of_joint r.pos r.lt (f := fun b x => f (fwd b x))
  intro x hx
  exact (hf _ (actionInChart_mem (img x hx))).comp (f := uncurry fwd) (p,x)
    (reg p i j x (sub hx) (img x hx))

theorem _root_.Kahler.Little.SmoothFamilyAt.of_clm
    {X B : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {β : ℝ} (T : E →L[ℝ] Space β X B) {v : P → E} (hv : ContDiffAt ℝ ∞ v p) :
    SmoothFamilyAt β (fun b (z : X) => Little.ev z (T (v b))) p :=
  ⟨T ∘ v,T.contDiff.contDiffAt.comp p hv,Eventually.of_forall fun _ _ => rfl⟩

namespace Coordinates
variable [Fintype κ] [DecidableEq I] (c : Coordinates a ι r)
  (reg : a.SmoothAction (fun b => σ b)) (inv : a.SmoothAction (fun b => (σ b).symm))
  (sub : D ⊆ (a.e i).source) (img : ∀ᶠ b in 𝓝 p, ∀ x ∈ D, σ b (a.e i x) ∈ (a.e j).target)
  {v w : P → E} (hv : ContDiffAt ℝ ∞ v p)
  (act : ∀ b x, r.ev x (ι (w b)) = r.ev ((σ b).symm x) (ι (v b)))
include c reg inv sub img hv act

set_option maxHeartbeats 600000 in
theorem inverseHessianField :
    SmoothFamilyAt r.β (fun b (z : D) =>
      a.hessian (fun y => r.ev y (ι (w b))) j (fwd b z)) p := by
  have m := img.self_of_nhds
  have der := smoothAt_inverseJet (p := p) (D := D) (φ := fwd) (ψ := back) r.pos r.lt
    (fun x hx => reg _ _ _ x (sub hx) (m x hx))
    (fun x hx => inv _ _ _ _ (actionInChart_mem (m x hx)) (actionInChart_back (sub hx) (m x hx)))
  obtain ⟨T,e⟩ := c.derivativePair sub
  have vf := SmoothFamilyAt.of_clm T hv
  refine ((vf.prod der).map smooth_inverseHessian).congr ?_
  filter_upwards [img] with b mb
  intro z
  rw [e]
  exact (hessian_through_inverse (act b) (c.regular (v b)) inv (sub z.property) (mb _ z.property)).symm

end Coordinates
end Kahler.ComplexCover

