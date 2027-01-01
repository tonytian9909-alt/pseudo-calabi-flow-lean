module

public import Kahler.EnergyCompletion

/-! # Changing the energy norm on a common test space

The comparison constants are fixed on tests. They pass to the completion
without loss, and the dual maps carry the constants in the opposite direction.
-/
@[expose] public section
namespace Kahler.EnergyCore

variable {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c d : EnergyCore Z H)
  {C D : ℝ}

/-- A one-sided bound on tests gives a continuous comparison map on all
energy vectors. This needs no relation between the ambient embeddings. -/
theorem exists_comparison (hC : 0 ≤ C)
    (fwd : ∀ x, ‖d.ofTest x‖ ≤ C * ‖c.ofTest x‖) :
    ∃ T : c.Space →L[ℝ] d.Space, (∀ x, T (c.ofTest x) = d.ofTest x) ∧ ‖T‖ ≤ C :=
  ⟨d.ofTest.extendOfNorm c.ofTest, LinearMap.extendOfNorm_eq c.denseRange_ofTest ⟨C,fwd⟩,
    LinearMap.opNorm_extendOfNorm_le c.denseRange_ofTest hC fwd⟩

variable [CompleteSpace H]

/-- Compatibility with the common embedding extends by density. -/
theorem comparison_inclusion (same : ∀ x, c.A x = d.A x)
    {T : c.Space →L[ℝ] d.Space} (test : ∀ x, T (c.ofTest x) = d.ofTest x)
    (u : c.Space) : d.inclusion (T u) = c.inclusion u := by
  refine isClosed_property c.denseRange_ofTest
    (isClosed_eq (d.inclusion.continuous.comp T.continuous) c.inclusion.continuous) ?_ u
  intro x
  rw [Function.comp_apply, test, d.inclusion_ofTest, c.inclusion_ofTest, same]

/-- Injectivity of each inclusion identifies the inverse without increasing
either bound. -/
theorem exists_equiv (same : ∀ x, c.A x = d.A x) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (fwd : ∀ x, ‖d.ofTest x‖ ≤ C * ‖c.ofTest x‖)
    (rev : ∀ x, ‖c.ofTest x‖ ≤ D * ‖d.ofTest x‖) :
    ∃ e : c.Space ≃L[ℝ] d.Space, (∀ x, e (c.ofTest x) = d.ofTest x) ∧
      (∀ u, d.inclusion (e u) = c.inclusion u) ∧
      ‖e.toContinuousLinearMap‖ ≤ C ∧ ‖e.symm.toContinuousLinearMap‖ ≤ D := by
  obtain ⟨T,hT,nT⟩ := c.exists_comparison d hC fwd
  obtain ⟨S,hS,nS⟩ := d.exists_comparison c hD rev
  have jt := c.comparison_inclusion d same hT
  have js := d.comparison_inclusion c (fun x => (same x).symm) hS
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap T S
    (ContinuousLinearMap.ext fun u => d.inclusion_injective ((jt (S u)).trans (js u)))
    (ContinuousLinearMap.ext fun u => c.inclusion_injective ((js (T u)).trans (jt u))),
    hT,jt,nT,nS⟩

/-- Pull a functional on the second space back to the first. Both bounds
refer to the same pairing on the common dense test space. -/
theorem exists_dual_equiv (same : ∀ x, c.A x = d.A x) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (fwd : ∀ x, ‖d.ofTest x‖ ≤ C * ‖c.ofTest x‖)
    (rev : ∀ x, ‖c.ofTest x‖ ≤ D * ‖d.ofTest x‖) :
    ∃ e : (d.Space →L[ℝ] ℝ) ≃L[ℝ] (c.Space →L[ℝ] ℝ),
      (∀ F x, e F (c.ofTest x) = F (d.ofTest x)) ∧
      (∀ F, ‖e F‖ ≤ C * ‖F‖) ∧ (∀ G, ‖e.symm G‖ ≤ D * ‖G‖) := by
  obtain ⟨e,test,_,nf,nr⟩ := c.exists_equiv d same hC hD fwd rev
  refine ⟨e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ), fun F x => congrArg F (test x),
    fun F => ?_,fun G => ?_⟩
  · exact (F.opNorm_comp_le e.toContinuousLinearMap).trans
      ((mul_le_mul_of_nonneg_left nf (norm_nonneg F)).trans_eq (mul_comm _ _))
  · exact (G.opNorm_comp_le e.symm.toContinuousLinearMap).trans
      ((mul_le_mul_of_nonneg_left nr (norm_nonneg G)).trans_eq (mul_comm _ _))

end Kahler.EnergyCore
