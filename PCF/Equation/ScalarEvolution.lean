module

public import PCF.Equation.JointVelocity
public import PCF.Dissipation.SpeedNatural
public import Kahler.ScalarVariation
public import Kahler.CompactIntegral

/-! # Scalar curvature evolution for the pseudo-Calabi flow

On positive times the Poisson equation gives Δv = R̄ - R. Its derivative
is obtained by varying the metric and the Ricci tensor. In particular
there is no assumption on a separate evolution equation for the pressure.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel.Analysis
open Kahler MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} (r : c.Analysis)
  {φ : ℝ → H} (sol : c.model.Solution φ (Ici 0)) {t : ℝ} (ht : 0 < t)

include r sol in
theorem global_metric (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => (c.family.u (φ z.1)).metric i z.2)
      (Ioi 0 ×ˢ (a.e i).source) := by
  apply ComplexCover.Potential.joint_metric_order (u := fun s => c.family.u (φ s)) isOpen_Ioi
  have base := (c.smoothGeometry.background i).comp
    (contDiffOn_snd (s := Ioi (0 : ℝ) ×ˢ (a.e i).source)) (fun _ hz => hz.2)
  refine (((r.global_smooth sol i).add base).of_le (by simp)).congr ?_
  intro z hz
  exact sub_eq_iff_eq_add.mp (c.family.represents (φ z.1) i z.2 hz.2)

/-- The actual velocity as a test for fourth order identities. -/
def velocityTest : a.Test4 :=
  ⟨c.model.flowSpeed (φ t), fun i => (r.global_velocity_smooth sol ht i).of_le (by simp)⟩

@[simp] theorem velocityTest_val :
    (r.velocityTest sol ht).val = c.model.flowSpeed (φ t) := rfl

theorem scalar_deriv (x : X) :
    let u := c.family.u (φ t)
    let v := c.model.flowSpeed (φ t)
    HasDerivAt (fun s => c.charts.scalar (φ s) x)
      (-u.laplacian (u.laplacian v) x -
        (ComplexCover.Form.ricci u).contractTest u (r.velocityTest sol ht) x) t := by
  simp_rw [c.charts.scalar_intrinsic]
  refine ComplexCover.Potential.scalar_deriv (u := fun s => c.family.u (φ s))
    (r.velocityTest sol ht) ?_ (fun _ _ hy => c.metric_deriv sol ht hy) x
  intro i y hy
  exact ((r.global_metric sol i).contDiffAt
    ((isOpen_Ioi.prod (a.e i).open_source).mem_nhds (show (t,y) ∈ _ from ⟨ht,hy⟩))).of_le
      (by simp)

/-- Evolution of the signed scalar curvature defect, in the moving metric. -/
theorem scalarEvolution (x : X) :
    let u := c.family.u (φ t)
    let q := fun s => (c.family.u (φ s)).laplacian (c.model.flowSpeed (φ s))
    TimeIntegral.speed q t x = u.laplacian (q t) x +
      (ComplexCover.Form.ricci u).contractTest u (r.velocityTest sol ht) x := by
  have e (s : ℝ) : (c.family.u (φ s)).laplacian (c.model.flowSpeed (φ s)) x =
      c.model.Rbar - c.charts.scalar (φ s) x := c.charts.lapSpeed_scalar (φ s) x
  have d := ((r.scalar_deriv sol ht x).const_sub c.model.Rbar).deriv
  rw [neg_sub, sub_neg_eq_add, add_comm] at d
  unfold TimeIntegral.speed
  dsimp only
  simp_rw [e]
  exact d

end PCF.Flow.CoverModel.Analysis
