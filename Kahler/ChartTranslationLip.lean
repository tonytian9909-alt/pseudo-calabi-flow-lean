module

public import Kahler.ChartTranslation
public import Kahler.LocalLipFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Uniform control of local translations in an ambient metric

The ambient metric need only be locally comparable with chart distance.
Inside the chart we compose three local estimates. Off the common compact
support all the transformations are the identity on a neighbourhood.
-/
@[expose] public section
namespace Kahler
open Filter Set
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X]

section Chart
variable {W A : Type*} [MetricSpace W] [MetricSpace A]

/-- Local Lipschitz estimates for the chart parametrization and the coordinate map. -/
def ChartBiLip (e : OpenPartialHomeomorph W X) : Prop :=
  (∀ x ∈ e.source, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K e s) ∧
  (∀ x ∈ e.target, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K e.symm s)

theorem ChartBiLip.lipschitz_action [CompactSpace X] {e : OpenPartialHomeomorph W X}
    (h : ChartBiLip e) {K : Set W} (hk : IsCompact K) (sub : K ⊆ e.source)
    {α : A × W → W} (lip : LocallyLipschitz α)
    (maps : ∀ a z, z ∈ e.source → α (a,z) ∈ e.source)
    {σ : A → X → X} (ct : Continuous (fun p : A × X => σ p.1 p.2))
    (chart : ∀ a z, z ∈ e.source → σ a (e z) = e (α (a,z)))
    (outside : ∀ a x, x ∉ e '' K → σ a x = x) :
    ∀ a, ∃ L : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith L (σ b) := by
  apply lipschitz_family ct
  intro a x
  by_cases hx : x ∈ e.target
  · obtain ⟨L,V,hV,hL⟩ := h.2 x hx
    obtain ⟨M,S,hS,hM⟩ := lip (a,e.symm x)
    obtain ⟨N,T,hT,hN⟩ := h.1 _ (maps a _ (e.map_target hx))
    let pair := fun z : A × X => (z.1,e.symm z.2)
    have d : ContinuousAt pair (a,x) :=
      continuousAt_fst.prodMk ((e.continuousAt_symm hx).comp continuousAt_snd)
    have near : ∀ᶠ z in 𝓝 (a,x), z.2 ∈ e.target ∧ z.2 ∈ V ∧ pair z ∈ S ∧ α (pair z) ∈ T := by
      have proj := continuousAt_snd (p := (a,x))
      filter_upwards [proj.preimage_mem_nhds (e.open_target.mem_nhds hx),
        proj.preimage_mem_nhds hV, d.preimage_mem_nhds hS,
        (lip.continuous.continuousAt.comp d).preimage_mem_nhds hT] with z t v s m
      exact ⟨t,v,s,m⟩
    rw [nhds_prod_eq] at near
    obtain ⟨p,hp,q,hq,inside⟩ := eventually_prod_iff.mp near
    refine ⟨{b | p b},hp,{y | q y},hq,N * (M * L),fun b hb =>
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    have eval (u : X) (hu : q u) : σ b u = e (α (pair (b,u))) := by
      have mem := (inside hb hu).1
      exact (congrArg (σ b) (e.right_inv mem)).symm.trans (chart _ _ (e.map_target mem))
    obtain ⟨_,vy,sy,ty⟩ := inside hb hy
    obtain ⟨_,vz,sz,tz⟩ := inside hb hz
    have mid := hM.dist_le_mul _ sy _ sz
    simp only [pair, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at mid
    rw [eval y hy, eval z hz, NNReal.coe_mul, NNReal.coe_mul, mul_assoc, mul_assoc]
    exact (hN.dist_le_mul _ ty _ tz).trans (mul_le_mul_of_nonneg_left
      (mid.trans (mul_le_mul_of_nonneg_left (hL.dist_le_mul _ vy _ vz) M.coe_nonneg))
      N.coe_nonneg)
  · have cl := (hk.image_of_continuousOn (e.continuousOn.mono sub)).isClosed
    have out : x ∉ e '' K := fun ⟨_,hy,eq⟩ => hx (eq ▸ e.map_source (sub hy))
    refine ⟨univ,univ_mem,(e '' K)ᶜ,cl.isOpen_compl.mem_nhds out,1,fun b _ =>
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    rw [outside b y hy, outside b z hz, NNReal.coe_one, one_mul]

end Chart

namespace ChartTranslation
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompactSpace X]
  {e : OpenPartialHomeomorph W X} {y : W} (t : ChartTranslation e y)

theorem lipschitz (h : ChartBiLip e) :
    ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (t.σ b) :=
  h.lipschitz_action t.compact t.sub (t.smooth.of_le (m := 1) (by simp)).locallyLipschitz
    (fun a _ hz => t.maps a hz) (σ := fun b => t.σ b) t.continuous t.chart t.outside

theorem lipschitz_inv (h : ChartBiLip e) :
    ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (t.σ b).symm :=
  h.lipschitz_action t.compact t.sub (t.smooth_inv.of_le (m := 1) (by simp)).locallyLipschitz
    (fun a _ hz => t.maps_inv a hz) (σ := fun b => (t.σ b).symm)
    t.continuous_inv t.chart_inv t.outside_inv

end ChartTranslation
end Kahler
