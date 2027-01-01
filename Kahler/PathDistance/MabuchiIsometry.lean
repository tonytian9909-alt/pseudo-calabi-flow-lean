module

public import Kahler.PathDistance.LocalMabuchiMetric
public import Kahler.LocalOrbitPull
public import Kahler.CoverBiholomorphicEquiv
public import Kahler.PathDistance.D1Pull
import Kahler.NormalizedMetric
import Kahler.MetricRepresentative

/-! # Mabuchi distance under a common holomorphic pullback

A single pair of corresponding endpoints supplies a change of reference.
Pull back a smooth path, then project its velocity off constants in the
moving probability measure. This preserves the centered L² length.
No minimizing geodesic or global class action is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {f g f' g' : M → ℝ}

namespace Potential.MetricPull
variable {b b' u u' v v' : a.Potential} {σ : M → M}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Pullback transports the moving metrics and preserves the length of
the energy projection, even if the input path leaves the slice. -/
theorem mabuchiPath [Nonempty M] {ψ : M → ℝ} (m : b.MetricPull b' σ)
    (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
    (h : b.Represents b' ψ) (hs : a.SmoothScalar ψ) (p : b.DarvasPath ν) :
    ∃ q : b.DarvasPath ν, (∀ t ∈ Icc (0:ℝ) 1, (p.u t).MetricPull (q.u t) σ) ∧
      q.mabuchiLength = p.mabuchiLength := by
  obtain ⟨q,val,vel,_⟩ := m.darvasPath ν hol bij h hs p
  have pull (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (p.u t).MetricPull (q.u t) σ := by
    apply m.represented hol (p.rep t ht)
    have d := h.diff (q.rep t ht)
    rwa [val,add_sub_cancel_left] at d
  refine ⟨q,pull,?_⟩
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have change := (pull t ht).substitution ν hol bij
  have center : q.centeredVelocity t = p.centeredVelocity t ∘ σ := by
    funext x
    simp only [DarvasPath.centeredVelocity,vel,Function.comp_apply,
      change _ (p.continuous_velocity ht)]
  have ct : Continuous (p.centeredVelocity t) := (p.continuous_velocity ht).sub continuous_const
  rw [DarvasPath.mabuchiSpeed,DarvasPath.mabuchiSpeed,center]
  exact congrArg Real.sqrt (change _ (ct.pow 2))

variable [ConnectedSpace M]

/-- Obtain the background pullback from the first endpoint. It need
not be known in advance that every automorphism preserves the class. -/
private theorem map_chain (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice)
    (hf' : f' ∈ (Form.metric b).energySlice) (hg' : g' ∈ (Form.metric b).energySlice)
    (r : b.Represents u f) (r' : b.Represents u' f')
    (s : b.Represents v g) (s' : b.Represents v' g')
    (hol : a.MapsHolomorphically σ) (bij : Function.Bijective σ)
    (pf : u.MetricPull u' σ) (pg : v.MetricPull v' σ)
    {l : ℝ} (path : Chain (b.mabuchiEdge ν) f g l) :
    Chain (b.mabuchiEdge ν) f' g' l := by
  obtain ⟨p,start,finish,len,_⟩ := path_of_mabuchiChain hb hf path
  obtain ⟨k,d,pull⟩ := pf.exists_representative hol r.symm
  have sm : a.SmoothScalar (f' + (-f) ∘ σ) := by
    have ct := hol.regular le_rfl (f := -f) (fun i => (hf.1.charts i).neg)
    exact fun i => (hf'.1.charts i).add (ct i)
  obtain ⟨q,move,eq⟩ := pull.mabuchiPath ν hol bij (r'.add d) sm p
  have endpoint {x y : M → ℝ} {z z' : a.Potential}
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (e : p.φ t = x)
      (hy : y ∈ (Form.metric b).energySlice)
      (rx : b.Represents z x) (ry : b.Represents z' y)
      (m : z.MetricPull z' σ) : q.normalized t = y := by
    have rp := p.rep t ht
    rw [e] at rp
    have change := rp.metric_eq_of_metric rx (fun _ _ _ => rfl)
    have pulled : z.MetricPull (q.u t) σ := by
      intro i j y hi hj
      rw [move t ht hi hj,change j (a.inCharts σ i j y) ((a.e j).map_target hj)]
    obtain ⟨rq,zero,_⟩ := q.normalized_rep ht
    exact rq.eq_of_metric_eq_of_aubinMabuchi_eq ν ry
      ((pulled.shift _).same_target m) (zero.trans (hy.2.symm.trans (ry.aubinEnergy_eq ν)))
  have length := eq.trans len
  exact .edge (length ▸ q.mabuchiLength_nonneg)
    ⟨q,endpoint 0 (left_mem_Icc.mpr zero_le_one) start hf' r r' pf,
      endpoint 1 (right_mem_Icc.mpr zero_le_one) finish hg' s s' pg,length⟩

/-- Both pullback directions transport every chain length, so the
infima agree without any attainment hypothesis. -/
theorem mabuchiDistance_eq (hb : b.Smooth)
    (hf : f ∈ (Form.metric b).energySlice) (hg : g ∈ (Form.metric b).energySlice)
    (hf' : f' ∈ (Form.metric b).energySlice) (hg' : g' ∈ (Form.metric b).energySlice)
    (r : b.Represents u f) (r' : b.Represents u' f')
    (s : b.Represents v g) (s' : b.Represents v' g')
    (e : M ≃ M) (de : a.ComplexDifferentiable e) (di : a.ComplexDifferentiable e.symm)
    (pf : u.MetricPull u' e) (pg : v.MetricPull v' e) :
    b.mabuchiDistance ν f' g' = b.mabuchiDistance ν f g := by
  apply congrArg sInf
  ext l
  exact ⟨map_chain ν hb hf' hf hg r' r s' s (di.mapsHolomorphically (e := e.symm) de)
    e.symm.bijective (pf.symm de di) (pg.symm de di),
    map_chain ν hb hf hf' hg' r r' s s' (de.mapsHolomorphically di) e.bijective pf pg⟩

end Potential.MetricPull

namespace Form.LocallyKahler
variable [ConnectedSpace M] {G : a.Form} (h : G.LocallyKahler)
local notation "μ" => (volume : Measure (ι → ℂ))

include h in
/-- The normalized pullbacks of two smooth potentials have the same
Mabuchi distance as the originals. The automorphism must be common. -/
theorem distanceL2_pull (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (hf' : f' ∈ G.energySlice) (hg' : g' ∈ G.energySlice) (σ : a.Aut₀)
    (pf : G.pullsPerturbation f' f σ.val.val.toContinuousMap)
    (pg : G.pullsPerturbation g' g σ.val.val.toContinuousMap) :
    G.distanceL2 f' g' = G.distanceL2 f g := by
  have hol (z : a.Aut₀) : h.atlas.MapsHolomorphically (fun x => z • x) :=
    h.compatible.symm.holomorphic
      ((a.aut₀_complex z).mapsHolomorphically (e := MulAction.toPerm z) (a.aut₀_complex z⁻¹))
  have mem : σ.val.val.toContinuousMap ∈
      connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M) := by
    rw [← a.aut₀_biholomorphic]
    exact ⟨σ,rfl⟩
  have pair₁ := (h.pullsPerturbation_iff hf.1.charts hf'.1.charts mem).mpr pf
  have pair₂ := (h.pullsPerturbation_iff hg.1.charts hg'.1.charts mem).mpr pg
  rw [h.distanceL2_eq_mabuchiDistance μ hf' hg', h.distanceL2_eq_mabuchiDistance μ hf hg]
  rw [← h.energySlice_eq] at hf hg hf' hg'
  obtain ⟨_,_,r,_⟩ := (Form.mem_energySlice_iff μ).mp hf
  obtain ⟨_,_,r',_⟩ := (Form.mem_energySlice_iff μ).mp hf'
  obtain ⟨_,_,s,_⟩ := (Form.mem_energySlice_iff μ).mp hg
  obtain ⟨_,_,s',_⟩ := (Form.mem_energySlice_iff μ).mp hg'
  have d := (hol σ).complexDifferentiable
  exact Potential.MetricPull.mabuchiDistance_eq μ h.smooth hf hg hf' hg' r r' s s'
    (MulAction.toPerm σ) d (hol σ⁻¹).complexDifferentiable
    ((r.metricPull_iff_pair r' d).mpr pair₁) ((s.metricPull_iff_pair s' d).mpr pair₂)

end Form.LocallyKahler
end Kahler.ComplexCover
