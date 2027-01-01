module

public import Kahler.AtlasSmooth
public import Kahler.ChartTranslation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth parameter-dependent translations in all pairs of charts

Inside the chosen chart, the expression is a smooth composition with two
transition maps. Outside the compact support it agrees locally with a
single transition, uniformly in the parameter.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [TopologicalSpace X] {a : ComplexCover I κ X}
local notation "W" => (I → ℂ)

def SmoothAction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : ComplexCover I κ X) (σ : P → X → X) : Prop :=
  ∀ b i j z, z ∈ (a.e i).source → σ b (a.e i z) ∈ (a.e j).target →
    ContDiffAt ℝ ∞ (fun p : P × W => (a.e j).symm (σ p.1 (a.e i p.2))) (b,z)

theorem SmoothAction.reparam {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {σ : P → X → X}
    (h : a.SmoothAction σ) {ρ : Q → P} (hr : ContDiff ℝ ∞ ρ) :
    a.SmoothAction (σ ∘ ρ) := by
  intro b i j z hi hj
  exact (h (ρ b) i j z hi hj).comp (f := fun p : Q × W => (ρ p.1,p.2)) (b,z)
    ((hr.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

theorem tr_smooth {i j : κ} {z : W} (hi : z ∈ (a.e i).source)
    (hj : a.e i z ∈ (a.e j).target) : ContDiffAt ℝ ∞ (a.tr i j) z := by
  let := a.realAtlas
  have h := (a.contMDiffOn_param_smooth i).contMDiffAt ((a.e i).open_source.mem_nhds hi)
  have g := (a.contMDiffOn_coord_smooth j).contMDiffAt ((a.e j).open_target.mem_nhds hj)
  exact (ContMDiffAt.comp z g h).contDiffAt

variable [T2Space X] {k : κ} {y : I → ℂ}

theorem smoothAction_chart {K : Set W} (hk : IsCompact K) (sub : K ⊆ (a.e k).source)
    {α : W × W → W} (smooth : ContDiff ℝ ∞ α)
    (maps : ∀ b, MapsTo (fun z => α (b,z)) (a.e k).source (a.e k).source)
    {σ : W → X → X} (chart : ∀ b z, z ∈ (a.e k).source → σ b (a.e k z) = a.e k (α (b,z)))
    (outside : ∀ b x, x ∉ a.e k '' K → σ b x = x) : a.SmoothAction σ := by
  intro b i j z hi hj
  by_cases h : a.e i z ∈ (a.e k).target
  · let P (p : W × W) := α (p.1, a.tr i k p.2)
    have d : ContDiffAt ℝ ∞ P (b,z) :=
      smooth.contDiffAt.comp (b,z) (contDiffAt_fst.prodMk
        ((tr_smooth hi h).comp (f := Prod.snd) (b,z) contDiffAt_snd))
    have e : ∀ᶠ p in 𝓝 (b,z), σ p.1 (a.e i p.2) = a.e k (P p) := by
      filter_upwards [continuousAt_snd.eventually (a.tr_local hi h),
        ((a.e i).continuousAt hi |>.comp continuousAt_snd).eventually
          ((a.e k).open_target.eventually_mem h)] with p hp ht
      exact (congrArg (σ p.1) hp.symm).trans (chart p.1 _ (a.tr_mem ht))
    have src : P (b,z) ∈ (a.e k).source := maps b (a.tr_mem h)
    have tgt : a.e k (P (b,z)) ∈ (a.e j).target := e.self_of_nhds ▸ hj
    exact ((tr_smooth src tgt).comp _ d).congr_of_eventuallyEq
      (e.mono fun _ hp => congrArg (a.e j).symm hp)
  · have cl := (hk.image_of_continuousOn ((a.e k).continuousOn.mono sub)).isClosed
    have out : a.e i z ∉ a.e k '' K := fun ⟨_,hx,eq⟩ => h (eq ▸ (a.e k).map_source (sub hx))
    rw [outside _ _ out] at hj
    refine ((tr_smooth hi hj).comp (f := Prod.snd) (b,z) contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [((a.e i).continuousAt hi |>.comp continuousAt_snd).eventually
      (cl.isOpen_compl.eventually_mem out)] with p hp
    exact congrArg (a.e j).symm (outside p.1 _ hp)

theorem smoothAction_translation (t : ChartTranslation (a.e k) y) :
    a.SmoothAction (fun b => t.σ b) :=
  smoothAction_chart t.compact t.sub t.smooth t.maps t.chart t.outside

theorem smoothAction_translation_inv (t : ChartTranslation (a.e k) y) :
    a.SmoothAction (fun b => (t.σ b).symm) :=
  smoothAction_chart t.compact t.sub t.smooth_inv t.maps_inv t.chart_inv t.outside_inv

end Kahler.ComplexCover
