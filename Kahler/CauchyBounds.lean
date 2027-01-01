module

public import Kahler.CauchyGradient
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Compact support in the whole-space Cauchy problem

The joint source is uniformly continuous on the closed time slab.
The same spatial compact set controls the solution and its first two
spatial derivatives, including both endpoints.
-/

@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Function Filter
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : W → Hess W →L[ℝ] ℝ} {v f : ℝ → W → ℝ}

theorem Cauchy.uniform_source (p : Cauchy A v f) :
    UniformContinuousOn (uncurry f) (Icc 0 1 ×ˢ univ) := by
  obtain ⟨K,hK,out⟩ := p.compact
  rw [uniformContinuousOn_iff_restrict]
  refine HasCompactSupport.uniformContinuous_of_continuous ?_
    (continuousOn_iff_continuous_domRestrict.mp p.source)
  have closed : IsClosed (Icc (0:ℝ) 1 ×ˢ (univ : Set W)) := isClosed_Icc.prod isClosed_univ
  have compact : IsCompact (Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  refine HasCompactSupport.of_support_subset_isCompact
    (closed.isClosedEmbedding_subtypeVal.isCompact_preimage compact) ?_
  intro z hz
  refine ⟨z.property.1, ?_⟩
  by_contra h
  exact hz (out _ z.property.1 _ h).2

theorem Cauchy.bounded_derivatives (p : Cauchy A v f) :
    ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (v t)) x‖ ≤ M := by
  obtain ⟨K,hK,out⟩ := p.compact
  have all := p.cont.prodMk (p.continuous_gradient.prodMk p.hessian)
  have compact : IsCompact (Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨M,cap⟩ := compact.exists_bound_of_continuousOn
    (E := ℝ × (W →L[ℝ] ℝ) × Hess W) (all.mono (prod_mono Subset.rfl (subset_univ K)))
  refine ⟨max 0 M, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · have b := (cap (t,x) ⟨ht,hx⟩).trans (le_max_right 0 M)
    simpa only [Prod.norm_def, max_le_iff, uncurry_apply_pair] using b
  have near : v t =ᶠ[𝓝 x] (0 : W → ℝ) :=
    (hK.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => (out t ht y hy).1
  rw [(out t ht x hx).1, near.fderiv.fderiv_eq, near.fderiv_eq,
    fderiv_zero, fderiv_zero, Pi.zero_apply, Pi.zero_apply]
  simp

end Kahler.Schauder
