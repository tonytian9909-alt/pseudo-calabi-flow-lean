module

public import Kahler.HolomorphicIncrement
public import Kahler.CoverMap
import Mathlib.Tactic.Abel

/-! # Holomorphic increments along a small motion

Only a germ at each diagonal point is fixed. The additive identity
holds close to that point even when the overlap is disconnected.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {U V : Set M} {x : M} {P Q : M → ℂ}

theorem HolomorphicOn.sub (h : a.HolomorphicOn U P) (k : a.HolomorphicOn V Q) :
    a.HolomorphicOn (U ∩ V) (P - Q) :=
  fun i y hy hz => (h i y hy hz.1).sub (k i y hy hz.2)

theorem HolomorphicOn.comp [DecidableEq ι] {σ : M → M} (h : a.HolomorphicOn U P)
    (d : a.MapsHolomorphically σ) : a.HolomorphicOn (σ ⁻¹' U) (P ∘ σ) := by
  intro i y hi hy
  obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
  have he : a.e j (a.inCharts σ i j y) = σ (a.e i y) := (a.e j).right_inv hj
  have c := h j (a.inCharts σ i j y) ((a.e j).map_target hj) (he.symm ▸
    (show σ (a.e i y) ∈ U from hy))
  exact (c.comp y ((d.smooth hi hj).differentiableAt (by simp))).congr_of_eventuallyEq
    ((d.chart_local hi hj).symm.mono fun _ e => congrArg P e)

/-- F is specified only up to equality near (x,x). -/
def IncrementAt (a : ComplexCover ι κ M) (f : M → ℝ) (F : M → M → ℂ) (x : M) : Prop :=
  ∃ (V : Set M) (H : M → ℂ), IsOpen V ∧ x ∈ V ∧ a.HolomorphicOn V H ∧
    (∀ z ∈ V, (H z).re = f z) ∧
    ∀ᶠ p : M × M in 𝓝 (x,x), F p.1 p.2 = H p.2 - H p.1

namespace IncrementAt
variable {f g h : M → ℝ} {F G H : M → M → ℂ}

theorem sub (p : a.IncrementAt f F x) (q : a.IncrementAt g G x) :
    a.IncrementAt (f - g) (F - G) x := by
  obtain ⟨U,P,op,m,d,r,e⟩ := p
  obtain ⟨V,Q,ov,n,c,s,k⟩ := q
  refine ⟨U ∩ V,P-Q,op.inter ov,⟨m,n⟩,d.sub c,fun z hz => ?_,?_⟩
  · simp only [Pi.sub_apply,Complex.sub_re,r z hz.1,s z hz.2]
  · filter_upwards [e,k] with z he hk
    simp only [Pi.sub_apply,he,hk]
    abel

theorem unique (p : a.IncrementAt f F x) (q : a.IncrementAt f G x) :
    ∀ᶠ z : M × M in 𝓝 (x,x), F z.1 z.2 = G z.1 z.2 := by
  obtain ⟨U,P,op,m,d,r,e⟩ := p
  obtain ⟨V,Q,ov,n,c,s,k⟩ := q
  have eq := d.sub_eventuallyEq c op ov (fun y hy => (r y hy.1).trans (s y hy.2).symm) m n
  filter_upwards [e,k,continuousAt_fst.eventually eq,continuousAt_snd.eventually eq]
    with z he hk ha hb
  rw [he,hk,sub_eq_sub_iff_sub_eq_sub]
  exact hb.trans ha.symm

/-- Close to the diagonal we can evaluate the increment on the graph of
any holomorphic map, including maps not fixing the base point. -/
theorem along [DecidableEq ι] (p : a.IncrementAt f F x) :
    ∀ᶠ z : M × M in 𝓝 (x,x), (F z.1 z.2).re = f z.2 - f z.1 ∧
      ∀ σ : M → M, a.MapsHolomorphically σ → σ z.1 = z.2 →
        ∀ i y, y ∈ (a.e i).source → a.e i y = z.1 →
          DifferentiableAt ℂ ((fun t => F t (σ t)) ∘ a.e i) y := by
  obtain ⟨U,P,op,m,d,r,e⟩ := p
  filter_upwards [eventually_eventually_nhds.mpr e,(op.prod op).eventually_mem ⟨m,m⟩]
    with z he hz
  refine ⟨by rw [he.self_of_nhds,Complex.sub_re,r _ hz.2,r _ hz.1],?_⟩
  intro σ hσ eq i y hy hyx
  have near : ContinuousAt (fun t => (a.e i t,σ (a.e i t))) y :=
    ((a.e i).continuousAt hy).prodMk (hσ.continuous.continuousAt.comp ((a.e i).continuousAt hy))
  have mem : a.e i y ∈ σ ⁻¹' U ∩ U := by
    rw [hyx]
    exact ⟨show σ z.1 ∈ U from eq.symm ▸ hz.2,hz.1⟩
  refine (((d.comp hσ).sub d) i y hy mem).congr_of_eventuallyEq ?_
  have base : (a.e i y,σ (a.e i y)) = z := by rw [hyx,eq]
  have ht : Tendsto (fun t => (a.e i t,σ (a.e i t))) (𝓝 y) (𝓝 z) := by
    rw [← base]
    exact near.tendsto
  exact ht.eventually he

end IncrementAt

/-- Uniformize an arbitrary open condition near the diagonal over K. -/
theorem eventually_graph {G : Type*} [TopologicalSpace G] [Group G] [MulAction G M]
    [ContinuousSMul G M] {K : Set M} {P : M × M → Prop} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,x), P z) :
    ∀ᶠ g : G in 𝓝 1, ∀ x ∈ K, P (x,g • x) := by
  let D := {z : G × M | P (z.2,z.1 • z.2)}
  have inside : ({1} : Set G) ×ˢ K ⊆ interior D := by
    rintro ⟨g,x⟩ ⟨hg,hx⟩
    have e : g = 1 := hg
    subst g
    apply mem_interior_iff_mem_nhds.mpr
    have cont : Continuous (fun z : G × M => (z.2,z.1 • z.2)) :=
      continuous_snd.prodMk continuous_smul
    exact (cont.continuousAt (x := (1,x))).eventually (by simpa only [one_smul] using h x hx)
  obtain ⟨U,V,op,_,m,sub,fit⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior inside
  exact (op.eventually_mem (m (mem_singleton _))).mono fun g hg x hx =>
    show (g,x) ∈ D from interior_subset (fit ⟨hg,sub hx⟩)

end Kahler.ComplexCover
