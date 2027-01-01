module

public import PCF.Stability.GradientTests
public import PCF.CkAlphaEstimate.SpeedFamily
public import Kahler.BallHessianSize
public import Kahler.CenterTest
public import Kahler.ChartTestBound
public import Kahler.GradientLimit
public import Kahler.CoverMass

/-! # Closing the smooth Rayleigh tests at zero energy

An almost holomorphic sequence is considered before imposing any
orthogonality. The gradient limit gives strong convergence in the
moving Dirichlet seminorm to a potential of the limit field. The mean, gradient norm and
all fixed-direction tests are then recovered from actual integrals.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler Kahler.ComplexCover MeasureTheory Set Filter PCF.Flow.ParabolicTheory
open PCF.ParabolicTheory.Stability
open scoped Topology

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis}

namespace HigherData
variable (d : HigherData r) {U : Set H}


include d in
/-- A fixed bound for the local mass of centered tests of unit energy.
Compactness of the coordinate image bounds both signs of the log ratio. -/
theorem chart_test_bound :
    letI := TopologicalSpace.induced c.coord inferInstance
    IsCompact (closure U) → ∀ i, ∃ C : ℝ, ∀ h : ↥(closure U), ∀ v : a.Test4,
      (∫ x, v.val x ∂(c.family.u h.val).probability ν) = 0 →
      (c.family.u h.val).dirichlet ν v.val = 1 →
      (∫ z in Metric.ball 0 1, ‖v.val (a.e i z)‖ ^ 2 ∂ν) ≤ C := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  intro hc i
  have coord : Continuous c.coord := continuous_induced_dom
  have density := c.continuous_family_F (g := id) coord
  obtain ⟨B,cap⟩ := (hc.prod isCompact_univ).exists_bound_of_continuousOn density.continuousOn
  obtain ⟨C,_,bound⟩ := c.family.b.chart_sq_of_moving_mean ν a.cutoffs d.unitAtlas r.poincare B i
  refine ⟨C,fun h v mean unit => ?_⟩
  have fm (x : X) : |c.family.F h.val x| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact cap (h.val,x) ⟨h.property,mem_univ _⟩
  simpa only [unit,mul_one] using bound (c.family.represents h.val) fm (Test4.twice v) mean

theorem continuous_fixed_energy (bound : UniformGeometry d.obs U) (y : a.Test4) :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous fun h : ↥(closure U) => (c.family.u h.val).dirichlet ν y.val := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  have hy := Test4.twice y
  have lap := d.unitAtlas.continuous_fixed_laplacian (b := fun h : ↥(closure U) =>
    c.family.u h.val) (d.total_family bound) hy
  simp_rw [← Potential.pairing_self _ a.cutoffs ν hy, Potential.pairing]
  exact (c.continuous_moving_integral (g := Subtype.val) (coord.comp continuous_subtypeVal)
    (f := fun h x => y.val x * (c.family.u h.val).laplacian y.val x)
    (((a.continuous_test hy).comp continuous_snd).mul lap)).neg

theorem continuous_fixed_trace (bound : UniformGeometry d.obs U)
    (k : a.Potential) (u : a.Test4) :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous fun h : ↥(closure U) => ∫ x,
      k.gradEnergy u.val x * Wedge.trace ((c.family.u h.val).frame k x).w
      ∂(c.family.u h.val).probability ν := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  have tr := d.unitAtlas.continuous_trace_fixed (b := fun h : ↥(closure U) =>
    c.family.u h.val) (d.total_family bound) k
  exact c.continuous_moving_integral (g := Subtype.val) (coord.comp continuous_subtypeVal)
    (f := fun h x => k.gradEnergy u.val x * Wedge.trace ((c.family.u h.val).frame k x).w)
    (((k.continuous_gradEnergy (Test4.twice u)).comp continuous_snd).mul tr)


theorem test_limit (bound : UniformGeometry d.obs U) :
    letI := TopologicalSpace.induced c.coord inferInstance
    let K := closure U
    ∀ (p : ℕ → K) (l : K), Tendsto p atTop (𝓝 l) → ∀ (v : ℕ → a.Test4) (y : a.Test4),
      Tendsto (fun j => (c.family.u (p j).val).dirichlet ν ((v j).val - y.val)) atTop (𝓝 0) →
      ∀ z : Direction c.family.u, Tendsto
        (fun j => (gradientTests c.family.u ν K).pairing (p j,v j) z) atTop
        (𝓝 ((gradientTests c.family.u ν K).pairing (l,y) z)) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  intro K p l hp v y close z
  let k := c.family.u z.base
  have coord : Continuous c.coord := continuous_induced_dom
  have fixed : Continuous (fun h : K => k.integratedAction ν (c.family.u h.val)
      z.potential.val y.val) :=
    c.continuous_moving_integral (g := Subtype.val) (coord.comp continuous_subtypeVal)
      (f := fun _ => k.gradientAction z.potential.val y.val)
      ((k.continuous_gradientAction (Test4.twice _) (Test4.twice _)).comp continuous_snd)
  exact k.integratedAction_limit ν (g := fun j => c.family.u (p j).val) (v := v) (y := y)
    z.potential (((d.continuous_fixed_trace bound k z.potential).tendsto l).comp hp)
    ((fixed.tendsto l).comp hp) close

theorem spectral_compact (solve : BallDbar ν) (bound : UniformGeometry d.obs U) :
    letI := TopologicalSpace.induced c.coord inferInstance
    IsCompact (closure U) →
      (gradientTests c.family.u ν (closure U)).CompactAtZero := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  let : FirstCountableTopology H := TopologicalSpace.firstCountableTopology_induced _ _ c.coord
  intro hc x norm vanish
  let K := closure U
  let p (j : ℕ) : K := (x j).1
  let v (j : ℕ) : a.Test4 := (x j).2
  let g (j : ℕ) := c.family.u (p j).val
  have unit (j : ℕ) : (g j).dirichlet ν (v j).val = 1 := (norm j).2.1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨l, σ, inc, lim⟩ := CompactSpace.tendsto_subseq p
  let family (h : K) := c.family.u h.val
  have vol (h : K) : ((family h).volume ν).real univ = (c.family.b.volume ν).real univ :=
    ((c.family.represents h.val).mass_real a.cutoffs ν).symm
  have reg := c.smoothGeometry.background.of_represents
    (c.family.represents l.val) (c.smoothGeometry.smooth l.val)
  have dim : 0 < Fintype.card (Fin n) := by simpa using c.dim
  obtain ⟨τ,mon,y,_,hol,close⟩ := d.unitAtlas.gradient_limit (b := family) (d.total_family bound)
    vol solve dim lim reg (v ∘ σ) (fun i => by
      obtain ⟨C,cap⟩ := d.chart_test_bound hc i
      exact ⟨C,fun j => cap (p (σ j)) (v (σ j)) (norm (σ j)).1 (unit (σ j))⟩)
    (fun j => unit (σ j)) (vanish.comp inc.tendsto_atTop)
  let ρ := σ ∘ τ
  have conv : Tendsto (p ∘ ρ) atTop (𝓝 l) := lim.comp mon.tendsto_atTop
  let b := c.family.u l.val
  let z := Test4.center y b ν
  have cl : Tendsto (fun j => (g (ρ j)).dirichlet ν ((v (ρ j)).val - z.val)) atTop (𝓝 0) :=
    close.congr fun j => ((g (ρ j)).dirichlet_sub_center b ν (v (ρ j)) y).symm
  have one : b.dirichlet ν z.val = 1 :=
    tendsto_nhds_unique (((d.continuous_fixed_energy bound z).tendsto l).comp conv)
      (Potential.dirichlet_limit_of_unit a.cutoffs ν (g := g ∘ ρ) (v := v ∘ ρ) (y := z)
        (fun j => unit (ρ j)) cl)
  have zero : b.lichnerowiczEnergy ν z.val = 0 := (b.lichnerowiczEnergy_center b ν y).trans
    ((b.lichnerowiczEnergy_zero_iff_holomorphic ν y).mpr hol)
  exact ⟨(l,z), ⟨b.mean_center ν y,one,zero.le.trans zero_le_one⟩, zero, ρ, inc.comp mon,
    d.test_limit bound (p ∘ ρ) l conv (v ∘ ρ) z cl⟩

end HigherData
end PCF.Flow.CoverModel
