module

public import Kahler.Heat.HeatInitial
public import Kahler.CompletedLp
public import Kahler.Heat.HeatVolume
public import Kahler.ChartRiemannian
public import Kahler.RealModel
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # Classical real heat flow on a closed manifold

Grigor'yan, Analysis on Manifolds, §4.2, Theorem 4.6 and (4.4),
restricted to continuous initial data. The generator here is the
divergence of the gradient. Only positive times are specified.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {k : a.Potential}

/-- Real heat equation in divergence form, with no regularity or
prescribed value at nonpositive times. -/
structure RawHeat (k : a.Potential) (v : ℝ → X → ℝ) : Prop where
  smooth :
    letI := a.realAtlas
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioi 0 ×ˢ univ)
  generator : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => v s x) (k.laplaceBeltrami (v t) x) t

/-- The same equation on a path of continuous maps. -/
abbrev DivergenceHeat (k : a.Potential) (v : ℝ → C(X, ℝ)) : Prop :=
  k.RawHeat (fun t => v t)

theorem RawHeat.congr_positive {v u : ℝ → X → ℝ} (e : k.RawHeat v)
    (pos : ∀ t, 0 < t → u t = v t) : k.RawHeat u := by
  let := a.realAtlas
  refine ⟨e.smooth.congr (fun p hp => congrFun (pos _ hp.1) _),fun t ht x => ?_⟩
  rw [pos t ht]
  exact (e.generator t ht x).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun s hs => congrFun (pos s hs) x)

theorem RawHeat.slice {v : ℝ → X → ℝ} (h : k.RawHeat v) {t : ℝ} (ht : 0 < t) :
    Continuous (v t) := by
  let := a.realAtlas
  exact continuousOn_univ.mp (h.smooth.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht,mem_univ _⟩))

theorem RawHeat.bundle {v : ℝ → X → ℝ} (h : k.RawHeat v) :
    ∃ u : ℝ → C(X, ℝ), k.DivergenceHeat u ∧ ∀ t, 0 < t → ⇑(u t) = v t := by
  let u (t : ℝ) : C(X, ℝ) := if ht : 0 < t then ⟨v t,h.slice ht⟩ else 0
  have pos (t : ℝ) (ht : 0 < t) : ⇑(u t) = v t := by simp [u,ht]
  exact ⟨u,h.congr_positive pos,pos⟩

variable [T2Space X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- The reference uses the completed, unnormalized Riemannian volume.
The initial datum is explicitly square integrable. Only the raw solution
and its L² error on the positive half-line occur in the conclusion. -/
def RiemannianHeat (k : a.Potential) : Prop :=
  letI := a.realAtlas
  ∀ (_ : CompactSpace X) (_ : ConnectedSpace X),
    letI := k.chartMetric
    letI := k.tangentMetric
    IsManifold 𝓘(ℝ,ι → ℂ) ∞ X → 𝓘(ℝ,ι → ℂ).boundary X = ∅ →
    0 < Module.finrank ℝ (ι → ℂ) → k.MetricRegular ∞ →
    IsRiemannianManifold 𝓘(ℝ,ι → ℂ) X → CompleteSpace X →
    k.IsCompletedVolume k.riemannianVolume →
    ∀ f : X → ℝ, Continuous f →
      MemLp (α := NullMeasurableSpace X k.riemannianVolume) f 2 k.riemannianVolume.completion →
      ∃ v : ℝ → X → ℝ, k.RawHeat v ∧
        Tendsto (fun t => eLpNorm (α := NullMeasurableSpace X k.riemannianVolume)
          (v t - f) 2 k.riemannianVolume.completion) (𝓝[>] 0) (𝓝 0)

end

variable [MetricSpace X] {a : ComplexCover ι κ X} {k : a.Potential}

theorem divergenceHeat_iff {v : ℝ → C(X, ℝ)} : k.DivergenceHeat v ↔ k.HeatEvolution v := by
  let := a.realAtlas
  constructor
  · intro h
    refine ⟨h.smooth,fun t ht x => ?_⟩
    have slice : a.Twice (v t) := fun i => by
      have reg := (a.joint_contMDiffOn_iff le_rfl (Ioi 0) (fun p => v p.1 p.2)).mp h.smooth i
      exact (reg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)).of_le (by simp)
    rw [k.leviCivitaLaplacian_eq_divergence x
      ((slice _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x)))]
    exact h.generator t ht x
  · intro h
    refine ⟨h.smooth,fun t ht x => ?_⟩
    rw [k.laplaceBeltrami_eq (h.space t ht)]
    exact h.time t ht x

theorem HeatEvolution.congr_positive {v u : ℝ → C(X, ℝ)}
    (e : k.HeatEvolution v) (pos : ∀ t : ℝ, 0 < t → u t = v t) :
    k.HeatEvolution u :=
  divergenceHeat_iff.mp ((divergenceHeat_iff.mpr e).congr_positive
    (fun t ht => congrArg DFunLike.coe (pos t ht)))

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- Recover the Borel L² trace by using only the positive-time slices
of the scalar solution. Completing the measure does not change the norm
of their differences with the continuous initial function. -/
theorem RiemannianHeat.bundled [CompactSpace X] (ref : k.RiemannianHeat)
    (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι) (reg : k.MetricRegular ∞)
    (f : C(X, ℝ)) : ∃ v : ℝ → C(X, ℝ), k.DivergenceHeat v ∧ k.L2Trace v f := by
  let := k.riemannianVolume_finite
  have dim : 0 < Module.finrank ℝ (ι → ℂ) := by
    rw [real_model_dimension]
    exact Nat.mul_pos (by decide) hn
  let := a.realAtlas
  obtain ⟨v,hv,tr⟩ := ref inferInstance conn a.realAtlas_smooth
    ModelWithCorners.Boundaryless.boundary_eq_empty dim reg k.chartMetric_riemannian
    (by let := k.chartMetric; infer_instance) k.isCompletedVolume f f.continuous (memLp_completion _ (f.memLp _ ℝ))
  obtain ⟨u,heat,pos⟩ := hv.bundle
  refine ⟨u,heat,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (p := 2) (μ := k.riemannianVolume)
    (fun t => ⇑(u t)) (fun t => (u t).memLp _ ℝ) f (f.memLp _ ℝ)).mpr
  refine tr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← pos t ht, eLpNorm_completion _ ((u t).continuous.sub f.continuous).stronglyMeasurable]

/-- Set the value at time zero, convert the generator in the chosen
charts, and pass to mean square convergence in probability volume. -/
theorem RiemannianHeat.existence [CompactSpace X] (ref : k.RiemannianHeat)
    (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι) (reg : k.MetricRegular ∞) :
    k.HeatExistence := by
  intro f
  obtain ⟨v,heat,tr⟩ := ref.bundled conn hn reg f
  let u (t : ℝ) := if t = 0 then f else v t
  have pos (t : ℝ) (ht : 0 < t) : u t = v t := ite_eq_right ht.ne'
  refine ⟨u,ite_eq_left rfl,(divergenceHeat_iff.mp heat).congr_positive pos, tr.meanSquare.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [pos s hs]

end Kahler.ComplexCover.Potential
