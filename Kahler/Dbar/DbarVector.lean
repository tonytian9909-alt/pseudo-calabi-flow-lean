module

public import Kahler.Dbar.DbarCompact

/-! # Strong local L² compactness in all components of a vector field

Apply the scalar estimate with one index for each chart and component.
The conclusion controls the ambient sup norm, so it also controls the
action of bounded chart differentials on the limiting fields.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology Set

theorem pi_norm_sq_le_sum {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E]
    (x : I → E) : ‖x‖^2 ≤ ∑ i, ‖x i‖^2 := by
  have h : 0 ≤ ∑ i, ‖x i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) h]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

theorem integral_sq_pi_tendsto {M I E : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [Fintype I] [NormedAddCommGroup E]
    {μ : Measure M} [IsLocallyFiniteMeasure μ] {K : Set M} (hk : IsCompact K)
    {f : ℕ → M → I → E} (cf : ∀ n, ContinuousOn (f n) K)
    (lim : ∀ i, Tendsto (fun n => ∫ x in K, ‖f n x i‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, ‖f n x‖^2 ∂μ) atTop (𝓝 0) := by
  have both := tendsto_finsetSum Finset.univ (fun i _ => lim i)
  simp only [Finset.sum_const_zero] at both
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) both
  have int (i : I) (_ : i ∈ Finset.univ) : IntegrableOn (fun x => ‖f n x i‖^2) K μ :=
    ((((continuous_apply i).comp_continuousOn (cf n)).norm).pow 2).integrableOn_compact hk
  rw [← integral_finsetSum _ int]
  exact integral_mono (((cf n).norm.pow 2).integrableOn_compact hk)
    (integrable_finsetSum _ int) (fun x => pi_norm_sq_le_sum (f n x))

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
local notation "W" => (ι → ℂ)

/-- A full sequence of local vector fields on finitely many coordinate
balls. The fields need only be C¹ on the closed balls. -/
theorem BallDbar.holomorphic_vector_subseq (solve : BallDbar ν)
    (hn : 0 < Fintype.card ι) {z : κ → W} {R : κ → ℝ} {B : κ → ι → ℝ}
    {F : κ → ℕ → W → W}
    (hr : ∀ j, 0 < R j)
    (sm : ∀ j n x, x ∈ closedBall (z j) (R j) → ContDiffAt ℝ 1 (F j n) x)
    (cap : ∀ j i n, (∫ x in ball (z j) (R j), ‖F j n x i‖^2 ∂ν) ≤ B j i)
    (small : ∀ j i, Tendsto (fun n => ∫ x in ball (z j) (R j),
      dbarMass (fun y => F j n y i) x ∂ν) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ g : κ → W → W,
      (∀ j x, x ∈ ball (z j) (R j) → ContDiffAt ℂ 2 (g j) x) ∧
      ∀ j, ∀ K ⊆ ball (z j) (R j), IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F j (φ n) x - g j x‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨φ,mono,g,hg,conv⟩ := solve.holomorphic_subseq_family hn (κ := κ × ι)
    (z := fun j => z j.1) (R := fun j => R j.1) (B := fun j => B j.1 j.2)
    (F := fun j n y => F j.1 n y j.2) (fun j => hr j.1)
    (fun j n x hx => contDiffAt_pi.mp (sm j.1 n x hx) j.2)
    (fun j => cap j.1 j.2) (fun j => small j.1 j.2)
  let G : κ → W → W := fun j x i => g (j,i) x
  have reg (j x) (hx : x ∈ ball (z j) (R j)) : ContDiffAt ℂ 2 (G j) x :=
    contDiffAt_pi.mpr fun i => hg (j,i) x hx
  refine ⟨φ,mono,G,reg,?_⟩
  intro j K sub hk
  exact integral_sq_pi_tendsto hk (f := fun n x => F j (φ n) x - G j x)
    (fun n x hx => ((sm j (φ n) x (ball_subset_closedBall (sub hx))).continuousAt.sub
      (reg j x (sub hx)).continuousAt).continuousWithinAt)
    (fun i => conv (j,i) K sub hk)

end Kahler
