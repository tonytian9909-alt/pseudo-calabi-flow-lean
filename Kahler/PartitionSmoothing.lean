module

public import Kahler.FiniteSampling
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth approximation at one metric scale

Sample one value in each ball of a finite cover and interpolate with a
smooth subordinate partition of unity. The metric is only required to
induce the topology. No continuity of the sampled function is needed.
The cover and the seminorm cost are chosen before the sampled function.
-/
@[expose] public section
noncomputable section
namespace Kahler
open scoped Manifold ContDiff
open Set Metric

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [MetricSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H}

namespace PartitionSmoothing

variable {ι : Type*} [Fintype ι] (ρ : SmoothPartitionOfUnity ι I X univ)
  (c : ι → X) (v : X → ℝ)

/-- A fixed linear operator, with no continuity requirement on its input. -/
def sample : (X → ℝ) →ₗ[ℝ] C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  FiniteSampling.sample (fun i => ρ i) c

theorem sample_apply (x : X) : sample ρ c v x = ∑ i, v (c i) * ρ i x :=
  map_sum (ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ)) (R := ℝ) (n := ∞) x)
    (fun i => v (c i) • ρ i) Finset.univ

theorem sum_one (x : X) : ∑ i, ρ i x = 1 := by
  rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ x)]

theorem sample_one : sample ρ c 1 = 1 := by
  refine ContMDiffMap.ext fun x => ?_
  simp only [sample_apply, Pi.one_apply, one_mul, sum_one]
  rfl

theorem sample_error {σ η : ℝ} (hρ : ρ.IsSubordinate (fun i => ball (c i) σ))
    (hv : ∀ x y, dist x y ≤ σ → |v x - v y| ≤ η) (x : X) :
    |v x - sample ρ c v x| ≤ η := by
  rw [sample_apply]
  exact FiniteSampling.error (fun i => ρ.nonneg i x) (sum_one ρ x) fun i hi =>
    hv x (c i) (mem_ball.mp (hρ i (subset_tsupport _ hi))).le

/-- A single constant can be subtracted from all samples. Coefficients
whose partition functions have seminorm zero require no size bound. -/
theorem sample_bound (d : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hd : d 1 = 0)
    {b B : ℝ} (hv : ∀ i, d (ρ i) ≠ 0 → |v (c i) - b| ≤ B) :
    d (sample ρ c v) ≤ B * ∑ i, d (ρ i) :=
  FiniteSampling.bound (fun i => ρ i) c v d ((congrArg d (sample_one ρ c)).trans hd) hv

/-- For local seminorms, only balls meeting the evaluation point
contribute. This replaces the global oscillation by the local one. -/
theorem sample_local_bound {σ η : ℝ} (hρ : ρ.IsSubordinate (fun i => ball (c i) σ))
    (hv : ∀ x y, dist x y ≤ σ → |v x - v y| ≤ η) (x : X)
    (d : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hd : d 1 = 0)
    (hl : ∀ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, x ∉ tsupport f → d f = 0) :
    d (sample ρ c v) ≤ η * ∑ i, d (ρ i) := by
  refine sample_bound ρ c v d hd (b := v x) fun i hi => ?_
  have hx : x ∈ tsupport (ρ i) := by_contra fun h => hi (hl (ρ i) h)
  rw [abs_sub_comm]
  exact hv _ _ (mem_ball.mp (hρ i hx)).le

end PartitionSmoothing

open PartitionSmoothing
variable [FiniteDimensional ℝ E] [CompactSpace X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

/-- A finite partition subordinate to balls of the prescribed radius. -/
theorem smooth_ball_partition {σ : ℝ} (hσ : 0 < σ) :
    ∃ t : Set X, t.Finite ∧ ∃ ρ : SmoothPartitionOfUnity t I X univ,
      ρ.IsSubordinate (fun i => ball i.val σ) := by
  obtain ⟨t, _, ht, hc⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hσ
  refine ⟨t, ht, SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ _
    (fun _ => isOpen_ball) ?_⟩
  rw [iUnion_subtype]
  exact hc

/-- At a fixed scale σ, one operator T preserves constants and one
cost K works for every input v. K depends only on the chosen partition
and d. Oscillation is allowed across disconnected components. -/
theorem partition_smoothing_uniform
    (d : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hd : d 1 = 0) {σ : ℝ} (hσ : 0 < σ) :
    ∃ T : (X → ℝ) →ₗ[ℝ] C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, T 1 = 1 ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : X → ℝ,
      (∀ η : ℝ, (∀ x y, dist x y ≤ σ → |v x - v y| ≤ η) → ∀ x, |v x - T v x| ≤ η) ∧
      (∀ B : ℝ, (∀ x y, |v x - v y| ≤ B) → d (T v) ≤ B * K) := by
  obtain ⟨t, ht, ρ, hρ⟩ := smooth_ball_partition (X := X) I hσ
  let := ht.fintype
  refine ⟨sample ρ Subtype.val, sample_one _ _, ∑ i, d (ρ i),
    Finset.sum_nonneg (fun _ _ => apply_nonneg _ _), fun v =>
    ⟨fun _ => sample_error ρ Subtype.val v hρ, ?_⟩⟩
  intro B hv
  exact FiniteSampling.oscillation_bound (fun i => ρ i) Subtype.val v d
    ((congrArg d (sample_one ρ Subtype.val)).trans hd) hv

/-- A smooth approximant at one metric scale, with a seminorm bound
uniform under additive shifts and independent of the particular input. -/
theorem partition_smoothing
    (d : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hd : d 1 = 0)
    {σ η B : ℝ} (hσ : 0 < σ) (_hη : 0 ≤ η) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → ℝ,
      (∀ x y, dist x y ≤ σ → |v x - v y| ≤ η) → (∀ x y, |v x - v y| ≤ B) →
      ∃ a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, (∀ x, |v x - a x| ≤ η) ∧ d a ≤ C := by
  obtain ⟨T, _, K, hK, h⟩ := partition_smoothing_uniform I d hd hσ
  exact ⟨B*K, mul_nonneg hB hK, fun v hv ho =>
    ⟨T v, (h v).1 η hv, (h v).2 B ho⟩⟩

/-- A local family of seminorms can use the smaller oscillation η.
For instance, a fixed smooth function has bounded gradient on a compact
manifold and its differential vanishes off its topological support.
Neither connectedness nor a global oscillation bound is needed. -/
theorem partition_smoothing_local
    (p : X → Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hp : ∀ x, p x 1 = 0)
    (hl : ∀ x (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), x ∉ tsupport f → p x f = 0)
    (hb : ∀ f, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, p x f ≤ M)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → ∀ v : X → ℝ,
      (∀ x y, dist x y ≤ σ → |v x - v y| ≤ η) →
      ∃ a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, (∀ x, |v x - a x| ≤ η) ∧ ∀ x, p x a ≤ η * K := by
  obtain ⟨t, ht, ρ, hρ⟩ := smooth_ball_partition (X := X) I hσ
  let := ht.fintype
  choose M hM hbound using hb
  refine ⟨∑ i, M (ρ i), Finset.sum_nonneg (fun _ _ => hM _), fun η hη v hv =>
    ⟨sample ρ Subtype.val v, sample_error ρ Subtype.val v hρ hv, fun x => ?_⟩⟩
  exact (sample_local_bound ρ Subtype.val v hρ hv x (p x) (hp x) (hl x)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound (ρ i) x) hη)

end Kahler
