module

public import Kahler.CoverEnergy
public import PCF.W1pEstimate.Static.CoverOscillation
public import PCF.W1pEstimate.Static.CoverMetric

/-! # Oscillations on the energy family of a fixed background

Only the two functional inequalities are external. Test functions,
volumes, gradients and the common normalization are constructed on the
given cover. No auxiliary frame occurs in the definition of the family.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open Kahler MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  (b u : a.Potential)

theorem length_density :
    u.length (b.ratio u) = fun x => Trace.gradientAt (b.frame u x) := by
  funext x
  rw [b.length_moving u]
  let s := b.frame u x
  have hg := ScalarHessian.grad_congr s.X s.Y (b.frame_F u x)
  change _ = Real.sqrt (Wedge.metric s.w
    (ScalarHessian.grad s.X s.Y s.F 0) (ScalarHessian.grad s.X s.Y s.F 0))
  rw [hg]
  rfl

theorem length_density_fixed :
    b.length (b.ratio u) = fun x => fixedGradientAt (b.frame u x) := by
  funext x
  rw [b.length_reference u]
  let s := b.frame u x
  have hg := ScalarHessian.grad_congr s.X s.Y (b.frame_F u x)
  change Real.sqrt (Wedge.metric s.reference.w
    (ScalarHessian.grad s.X s.Y (b.pull u (b.ratio u) x) 0)
    (ScalarHessian.grad s.X s.Y (b.pull u (b.ratio u) x) 0)) =
    Real.sqrt (∑ i, ‖ScalarHessian.grad s.X s.Y s.F 0 i‖^2)
  rw [hg]
  simp only [Wedge.metric, NormalPair.reference, NormalPair.w, inv_one, one_mul,
    real_inner_self_eq_norm_sq]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  [Fintype κ] (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {c m B : ℝ}

variable {b u} in
theorem OscillationTests.energy {φ P : M → ℝ} (h : b.Represents u φ)
    (dp : ∀ i, ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source)
    (poisson : ∀ x, u.laplacian P x = m - (b.frame u x).traceRicci)
    (ric : ∀ x i, |((b.frame u x).ricci (b.frame u x).g₀ i i).re| ≤ c) :
    OscillationTests (b.energyFamily w ν b.origin) (b.energyFamily w ν h.member) n c m φ P
      (fun x => Wedge.trace (b.frame u x).a) (fun x => Wedge.trace (b.frame u x).w)
      (fun x => (b.frame u x).traceRicci) := by
  simpa only [Fintype.card_fin] using of_cover (base := b.energyFamily w ν b.origin)
    (moving := b.energyFamily w ν h.member) h w ν rfl (b.origin_volume w ν) rfl
    (b.length_reference u) (b.length_moving u) (fun _ _ d => ⟨d, d⟩) dp
    (fun x => (b.frame_lap u dp x).trans (poisson x)) ric

variable {b}

/-- Constants are chosen before both potentials and pressures. -/
theorem uniform_cover_oscillation
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (hs : UniformMovingSobolev n (b.energyFamily w ν))
    (hB : 0 ≤ B) (hc : 0 ≤ c) (m : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ u : a.Potential, (∀ x, |b.ratio u x| ≤ B) →
      ∀ φ P : M → ℝ, b.Represents u φ →
      (∀ i, ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source) →
      (∀ x, u.laplacian P x = m - (b.frame u x).traceRicci) →
      (∀ x i, |((b.frame u x).ricci (b.frame u x).g₀ i i).re| ≤ c) →
      ∀ x y, |φ x - φ y| ≤ A ∧ |P x - P y| ≤ D := by
  obtain ⟨A, D, ha, hd, test⟩ := uniform_oscillation hp hs b.origin
    (b.origin_volume w ν) (b.origin_log w ν) hB hc m
  refine ⟨A, D, ha, hd, ?_⟩
  intro u hf φ P h dp poisson ric
  exact test h.member hf φ P _ _ _ (.energy w ν h dp poisson ric)

end PCF.ContinuationEstimates.Static
