module

public import Kahler.Energy.CoverAubinGreen
public import Kahler.CoverPartition

/-! # Normalizing the kernel of the scalar Laplacian

Green's formula determines the mean of a projected source. For the
homogeneous equation Poincaré and full support give pointwise rigidity.
-/
@[expose] public section
noncomputable section
open Kahler MeasureTheory Set

namespace Kahler.ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (u : a.Potential)

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
/-- A pointwise equation modulo constants determines the constant by
integration. Integrability of the source follows from the equation. -/
theorem laplacian_of_projected {v f : X → ℝ} (hv : a.Twice v)
    (eq : ∃ k : ℝ, ∀ x, u.laplacian v x = f x + k) (x : X) :
    u.laplacian v x = f x - ∫ y, f y ∂u.probability ν := by
  obtain ⟨k, hk⟩ := eq
  have hi : Integrable (u.laplacian v) (u.probability ν) :=
    (u.continuous_laplacian hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : f = fun x => u.laplacian v x - k := funext fun y => by rw [hk, add_sub_cancel_right]
  have mean : (∫ y, f y ∂u.probability ν) = -k := by
    rw [e, integral_sub hi (integrable_const _), u.mean_lap w ν hv]
    simp
  rw [mean, sub_neg_eq_add, hk]

end Kahler.ComplexCover.Potential

namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ f : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (ι → ℂ)) [haar : ν.IsAddHaarMeasure]

/-- Full support turns the L² conclusion into pointwise vanishing. -/
theorem integral_sq_zero (u : a.Potential) (hf : Continuous f) :
    (∫ x, f x ^ 2 ∂u.probability ν) = 0 ↔ ∀ x, f x = 0 := by
  have c : Continuous (fun x => f x ^ 2) := hf.pow 2
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    c.ae_eq_iff_eq _ continuous_zero]
  simp [funext_iff]

/-- Only a single member of the family is used. Compactness supplies
its log-density bound before the Poincaré inequality is applied. -/
theorem Represents.zero_of_dirichlet (p : b.Represents u φ)
    (hp : UniformMovingPoincare (b.energyFamily a.cutoffs ν)) (hf : a.Twice f)
    (mean : (∫ x, f x ∂u.probability ν) = 0) (hz : u.dirichlet ν f = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (b.continuous_ratio u).continuousOn
  obtain ⟨C, _, bound⟩ := hp.bounded (b.ratio u x)
  have pi := bound p.member (fun y => hx (mem_univ y))
  have vol : (b.energyFamily a.cutoffs ν p.member).volume = u.probability ν :=
    b.energy_volume a.cutoffs ν p.member
  have h1 (i) : ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source := (hf i).of_le (by norm_num)
  have adm : (b.energyFamily a.cutoffs ν p.member).Admissible f := by
    refine ⟨h1, a.continuous_test hf, ?_⟩
    rw [vol]
    exact ((u.continuous_length h1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sq := pi.centered adm (vol.symm ▸ mean)
  rw [MovingSlice.energy, vol] at sq
  change (∫ x, f x ^ 2 ∂u.probability ν) ≤ C * ∫ x, u.length f x ^ 2 ∂u.probability ν at sq
  simp_rw [u.length_energy] at sq
  rw [dirichlet] at hz
  rw [hz, mul_zero] at sq
  exact (u.integral_sq_zero ν (a.continuous_test hf)).mp
    (le_antisymm sq (integral_nonneg fun _ => sq_nonneg _))

end Kahler.ComplexCover.Potential
