module

public import Kahler.ClosedForm
public import Kahler.RechartRigidity
public import Kahler.HermitianPull
public import Kahler.FormConstantScalar
public import Kahler.ExactHessian

/-! # Smooth cscK uniqueness modulo the identity component

Berman–Berndtsson, arXiv:1405.0401, Theorem 1.3. The component is
taken inside the space of biholomorphisms with the compact-open topology.
Their order of pullback is ω₀ = σ*ω₁. The application takes ω₀ to be the
second metric, so that the group element acts on the first one.
-/
@[expose] public section
namespace Kahler.ComplexCover
open scoped ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

def Form.BermanUniqueness [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form) : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → T2Space M → IsManifold 𝓘(ℂ,ι → ℂ) ∞ M →
  0 < Fintype.card ι → G.IsKahler →
  ∀ U V : a.Form, U.IsKahler → V.IsKahler →
    Nonempty (U.diff G).DeRhamPrimitive → Nonempty (V.diff G).DeRhamPrimitive →
    U.ConstantScalar → V.ConstantScalar →
    ∃ σ ∈ connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M),
      a.PullsCoefficients U.coeff V.coeff σ

theorem Form.BermanUniqueness.inClass [MetricSpace M] [CompactSpace M]
    {a : ComplexCover ι κ M} {b : a.Potential}
    (ref : (Form.metric b).BermanUniqueness) (hn : 0 < Fintype.card ι) :
    External.CscKUniquenessIn b := by
  intro conn hb u v f g p q sf sg cu cv
  let := a.realAtlas
  obtain ⟨σ,mem,pull⟩ := ref inferInstance conn inferInstance a.complexAtlas_smooth hn
    (Form.locallyKahler_metric hb).isKahler (Form.metric v) (Form.metric u)
    (Form.locallyKahler_metric (hb.of_represents q sg)).isKahler
    (Form.locallyKahler_metric (hb.of_represents p sf)).isKahler
    (q.deRham sg) (p.deRham sf)
    ((Form.constantScalar_metric_iff v).mpr cv) ((Form.constantScalar_metric_iff u).mpr cu)
  rw [← a.aut₀_biholomorphic] at mem
  obtain ⟨e,rfl⟩ := mem
  exact ⟨e,Potential.metricPull_of_coefficients (a.aut₀_complex e) pull⟩

end Kahler.ComplexCover
