module

public import Kahler.AutClassUniform
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Choose

/-! # Bounds for automorphisms with a common Lipschitz constant

Arzelà–Ascoli gives a finite net in the space of forward maps. Choose
the centers among the group elements and compose on the right with
the inverse of a center. This controls the displacement from the
identity without any uniform estimate on the inverse maps.
-/
@[expose] public section
namespace Kahler
open Filter Metric Set
open scoped NNReal Topology

variable {M : Type*} [MetricSpace M]

/-- A fixed Lipschitz constant cuts out a compact family for a compact target. -/
theorem isCompact_lipschitz_maps {Y : Type*} [MetricSpace Y] [CompactSpace Y] (L : ℝ≥0) :
    IsCompact {f : C(M,Y) | LipschitzWith L f} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have eq : ContinuousMap.toFun '' {f : C(M,Y) | LipschitzWith L f} =
        {f : M → Y | LipschitzWith L f} := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f,hf.continuous⟩,hf,rfl⟩
    rw [eq]
    exact (isClosed_setOfPred_lipschitzWith L).isCompact
  · exact (LipschitzWith.uniformEquicontinuous _ L (fun f => f.property)).equicontinuous

variable [CompactSpace M]

/-- A subadditive length bounded on small displacements is bounded on
all elements whose forward action has Lipschitz constant at most L.
No topology on the group is required. -/
theorem length_bound_of_lipschitz_action {G : Type*} [Group G] [MulAction G M]
    (L : ℝ≥0) (ℓ : G → ℝ) (sub : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    {ε B : ℝ} (he : 0 < ε)
    (small : ∀ g : G, (∀ x : M, dist (g • x) x < ε) → ℓ g ≤ B) :
    ∃ C : ℝ, ∀ g : G, LipschitzWith L (fun x : M => g • x) → ℓ g ≤ C := by
  let S : Set C(M,M) := {f | LipschitzWith L f ∧ ∃ g : G, ∀ x : M, f x = g • x}
  have total : TotallyBounded S :=
    (isCompact_lipschitz_maps L).totallyBounded.subset fun _ hf => hf.1
  obtain ⟨T,st,fin,net⟩ := finite_approx_of_totallyBounded total ε he
  choose σ act using fun f : T => (st f.property).2
  let := fin.to_subtype
  obtain ⟨R,cap⟩ := (finite_range fun f : T => ℓ (σ f)).bddAbove
  refine ⟨B + R,fun g hg => ?_⟩
  let F : C(M,M) := ⟨fun x => g • x,hg.continuous⟩
  obtain ⟨f,hf,near⟩ := mem_iUnion₂.mp (net (show F ∈ S from ⟨hg,g,fun _ => rfl⟩))
  let t : T := ⟨f,hf⟩
  have localBound : ℓ (g * (σ t)⁻¹) ≤ B := by
    apply small
    intro x
    have h := (ContinuousMap.dist_lt_iff he).mp (mem_ball.mp near) ((σ t)⁻¹ • x)
    change dist (g • ((σ t)⁻¹ • x)) (t.val ((σ t)⁻¹ • x)) < ε at h
    rw [act t,smul_inv_smul] at h
    rwa [mul_smul]
  calc
    ℓ g = ℓ (g * (σ t)⁻¹ * σ t) := by rw [inv_mul_cancel_right]
    _ ≤ ℓ (g * (σ t)⁻¹) + ℓ (σ t) := sub _ _
    _ ≤ B + R := add_le_add localBound (cap (mem_range_self t))

namespace ComplexCover
variable {ι κ : Type*} [Fintype ι] (a : ComplexCover ι κ M)

/-- The compact-open topology converts the local length bound to a
single displacement threshold, chosen before the automorphism. -/
theorem aut₀_length_bound (L : ℝ≥0) (ℓ : a.Aut₀ → ℝ)
    (sub : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    (near : ∃ B : ℝ, ∀ᶠ g in 𝓝 1, ℓ g ≤ B) :
    ∃ C : ℝ, ∀ g : a.Aut₀, LipschitzWith L (fun x : M => g • x) → ℓ g ≤ C := by
  obtain ⟨B,bound⟩ := near
  obtain ⟨ε,he,small⟩ := a.aut₀_eventually_iff.mp bound
  exact length_bound_of_lipschitz_action L ℓ sub he small

/-- Chen–Zheng, Lemma 7.5, group estimate. A left-invariant distance
need only be continuous from the identity at the identity. -/
theorem aut₀_leftInvariant_bound (L : ℝ≥0) (d : a.Aut₀ → a.Aut₀ → ℝ)
    (cont : ContinuousAt (d 1) 1) (tri : ∀ f g h, d f h ≤ d f g + d g h)
    (left : ∀ f g h, d (f * g) (f * h) = d g h) :
    ∃ C : ℝ, ∀ g : a.Aut₀, LipschitzWith L (fun x : M => g • x) → d 1 g ≤ C := by
  apply a.aut₀_length_bound L (d 1)
  · intro g h
    refine (tri 1 g (g * h)).trans_eq ?_
    rw [← left g 1 h,mul_one]
  · refine ⟨d 1 1 + 1,?_⟩
    exact (cont.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le

end ComplexCover
end Kahler
