module

public import Kahler.PathDistance.D1Path
public import Kahler.CoverSubstitution
public import Kahler.FixedJoint

/-! # Holomorphic pullback preserves the Darvas length

The fixed change of reference contributes an additive potential but
no velocity. Each moving probability measure transforms by the same
map. The length identity applies on the full space of potentials,
without imposing a normalization on the intermediate slices.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.MetricPull
open Set MeasureTheory
open scoped ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
section Paths
variable
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} {b b' : a.Potential} {σ : X → X} {ψ f g : X → ℝ}
  (metric : b.MetricPull b' σ) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
  (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
  (h : b.Represents b' ψ) (hs : a.SmoothScalar ψ)

include metric hol bij h hs

/-- Lift each smooth path with the exact pulled velocity at both endpoints. -/
theorem darvasPath (p : b.DarvasPath ν) :
    ∃ q : b.DarvasPath ν, (∀ t, q.φ t = ψ + p.φ t ∘ σ) ∧
      (∀ t, q.velocity t = p.velocity t ∘ σ) ∧ q.length = p.length := by
  have lift (t : ℝ) : ∃ v : a.Potential, t ∈ Icc (0:ℝ) 1 →
      b.Represents v (ψ + p.φ t ∘ σ) ∧ (p.u t).MetricPull v σ := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨v,rep,m⟩ := metric.exists_representative hol (p.rep t ht)
      exact ⟨v,fun _ => ⟨h.add rep,m⟩⟩
    exact ⟨b,fun ht' => (ht ht').elim⟩
  choose v hv using lift
  have speed : EqOn (fun t => ∫ x, |p.velocity t (σ x)| ∂(v t).probability ν)
      (fun t => ∫ x, |p.velocity t x| ∂(p.u t).probability ν) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (hv t ht).2.substitution ν hol bij _ (p.continuous_velocity ht).abs
  have cont : Continuous (fun z : ℝ × X => (z.1,σ z.2)) :=
    continuous_fst.prodMk (hol.continuous.comp continuous_snd)
  have snd (i : κ) : MapsTo Prod.snd (Icc (0:ℝ) 1 ×ˢ (a.e i).source) (a.e i).source :=
    fun _ hy => hy.2
  let q : b.DarvasPath ν := {
    φ := fun t => ψ + p.φ t ∘ σ
    u := v
    velocity := fun t => p.velocity t ∘ σ
    rep := fun t ht => (hv t ht).1
    smooth := fun i => ((hs i).comp contDiffOn_snd (snd i)).add
      (hol.joint_closed (u := p.φ) le_rfl p.smooth i)
    deriv := fun t ht x => (p.deriv t ht (σ x)).const_add (ψ x)
    continuous := p.continuous.comp cont.continuousOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
    integrable := p.integrable.congr (speed.symm.mono uIoc_subset_uIcc) }
  exact ⟨q,fun _ => rfl,fun _ => rfl,intervalIntegral.integral_congr speed⟩

theorem darvasEdge {r : ℝ} (edge : b.darvasEdge ν f g r) :
    b.darvasEdge ν (ψ + f ∘ σ) (ψ + g ∘ σ) r := by
  obtain ⟨p,rfl,rfl,rfl⟩ := edge
  obtain ⟨q,val,_,len⟩ := metric.darvasPath ν hol bij h hs p
  exact ⟨q,val 0,val 1,len⟩

end Paths

/-- Apply to the inverse action for the reverse inequality in (6.7). -/
theorem darvas_le [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover I κ X} {b b' : a.Potential} {σ : X → X} {ψ f g : X → ℝ}
    (metric : b.MetricPull b' σ) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
    (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
    (h : b.Represents b' ψ) (hs : a.SmoothScalar ψ)
    (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) :
    b.darvasDistance ν (ψ + f ∘ σ) (ψ + g ∘ σ) ≤ b.darvasDistance ν f g :=
  b.darvas_le_of_map ν hf hg (fun u => ψ + u ∘ σ)
    (fun _ _ _ => metric.darvasEdge ν hol bij h hs)

end Kahler.ComplexCover.Potential.MetricPull
