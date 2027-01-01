module

public import Kahler.CoordinatePullback
public import Kahler.ChartTranslationLip
public import Kahler.FixedJoint
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Precomposing scalar fields by a fixed spatial map

Use the same bounded pullback in the weak space for every point of a path,
including its time endpoints. No action of an inverse map is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter Little
open scoped Topology ContDiff NNReal

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} {σ : X → X} (hol : a.MapsHolomorphically σ)
  (lip : ∀ i, ChartBiLip (a.e i))

include hol lip

/-- Local comparison in the two charts gives a global Lipschitz constant. -/
theorem MapsHolomorphically.lipschitz : ∃ K, LipschitzWith K σ := by
  have localLip : LocallyLipschitz σ := by
    intro x
    obtain ⟨i,hi⟩ := a.covers x
    obtain ⟨j,hj⟩ := a.covers (σ x)
    let e := a.e i
    let d := a.e j
    let g := a.inCharts σ i j
    have h : σ (e (e.symm x)) ∈ d.target := by rw [e.right_inv hi]; exact hj
    have smooth : ContDiffAt ℝ ∞ g (e.symm x) :=
      (hol.smooth (e.map_target hi) h).restrict_scalars ℝ
    obtain ⟨K,S,hs,k⟩ := (lip i).2 x hi
    obtain ⟨L,T,ht,l⟩ := (smooth.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    obtain ⟨M,U,hu,m⟩ := (lip j).1 _ (d.map_target h)
    let V := S ∩ (e.target ∩ (e.symm ⁻¹' T ∩ ((g ∘ e.symm) ⁻¹' U ∩ σ ⁻¹' d.target)))
    have hv : V ∈ 𝓝 x := inter_mem hs (inter_mem (e.open_target.mem_nhds hi)
      (inter_mem ((e.continuousAt_symm hi).preimage_mem_nhds ht)
        (inter_mem ((smooth.continuousAt.comp (e.continuousAt_symm hi)).preimage_mem_nhds hu)
          (hol.continuous.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hj)))))
    have eq {z} (hz : z ∈ V) : (d ∘ g ∘ e.symm) z = σ z := by
      change d (d.symm (σ (e (e.symm z)))) = σ z
      rw [e.right_inv hz.2.1,d.right_inv hz.2.2.2.2]
    have lift := l.comp (k.mono (show V ⊆ S from inter_subset_left)) (fun _ hz => hz.2.2.1)
    have maps : MapsTo (g ∘ e.symm) V U := fun _ hz => hz.2.2.2.1
    have bound := m.comp lift maps
    refine ⟨M * (L * K),V,hv,fun y hy z hz => ?_⟩
    rw [← eq hy, ← eq hz]
    exact bound hy hz
  obtain ⟨K,bound⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
    localLip.locallyLipschitzOn
  exact ⟨K,lipschitzOnWith_univ.mp bound⟩

variable [Fintype κ] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F} {r : Realization X F}
  (c : a.Coordinates ι r)

include c in
/-- Precomposition gives compatible bounded linear maps in both coordinates. -/
theorem Coordinates.fixed_pullback :
    ∃ (T : E →L[ℝ] E) (S : F →L[ℝ] F),
      (∀ v, ι (T v) = S (ι v)) ∧ (∀ w x, r.ev x (S w) = r.ev (σ x) w) := by
  obtain ⟨K,h⟩ := hol.lipschitz lip
  let s := fun w => r.equiv.symm (pull r.pos h (r.equiv w))
  have val (w x) : r.ev x (s w) = r.ev (σ x) w := r.ev_symm _ _
  have cs : Continuous s := r.continuous_pull (g := fun _ => σ) continuous_id
    (hol.continuous.comp continuous_snd) (fun _ => ⟨K,Eventually.of_forall fun _ => h⟩) val
  let S : F →L[ℝ] F := {
    toFun := s
    map_add' := fun x y => r.sep _ _ fun z => by simp only [val, map_add]
    map_smul' := fun k x => r.sep _ _ fun z => by simp only [val, map_smul, RingHom.id_apply]
    cont := cs }
  have hσ : a.SmoothAction (fun _ : ℝ => σ) := fun b _ _ z hi hj =>
    ((hol.smooth hi hj).restrict_scalars ℝ).comp (f := Prod.snd) (b,z) contDiffAt_snd
  obtain ⟨u,cu,e⟩ := c.pull_action (σ := fun _ : ℝ => σ) (hol.continuous.comp continuous_snd)
    hσ (fun _ => ⟨K,Eventually.of_forall fun _ => h⟩)
  let t := fun v => u (0,v)
  have ct : Continuous t := cu.comp (continuous_const.prodMk continuous_id)
  have commute (v : E) : ι (t v) = S (ι v) :=
    r.sep _ _ fun x => (e (0,v) x).trans (val (ι v) x).symm
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_, cont := ct },S,commute,val⟩
  · intro x y
    apply c.injective
    simp only [commute, map_add]
  · intro k x
    apply c.injective
    simp only [commute, map_smul, RingHom.id_apply]

end Kahler.ComplexCover
