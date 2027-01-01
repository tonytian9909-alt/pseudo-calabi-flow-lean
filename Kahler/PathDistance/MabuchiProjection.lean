module

public import Kahler.PathDistance.MabuchiForm
public import Kahler.Energy.MabuchiEnergySmooth
public import Kahler.PathDistance.MabuchiJoin

/-! # Realization of a chain by one smooth zero-energy path

Project each piece before joining. The projection changes representatives
but preserves the moving probability. Every junction then agrees as a
function, including the additive constant.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory
open scoped ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  {f g : X → ℝ} {r : ℝ}

namespace DarvasPath

theorem project (p : b.DarvasPath ν) (hb : b.Smooth) :
    ∃ q : b.DarvasPath ν, q.φ = p.normalized ∧ q.LevelZero ∧
      q.mabuchiLength = p.mabuchiLength := by
  let u := fun t => (p.u t).shift (p.energy t)
  let q := of_smooth b ν p.normalized u (fun _ ht => (p.normalized_rep ht).1)
    (fun i => (p.smooth i).sub ((p.energy_smooth hb).comp contDiffOn_fst fun _ hz => hz.1))
  have zero : q.LevelZero := fun _ ht => (p.normalized_rep ht).2.1
  refine ⟨q,rfl,zero,zero.length_eq.trans ?_⟩
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have vel : q.velocity t = p.centeredVelocity t := by
    funext x
    exact ((q.deriv t (Ioo_subset_Icc_self ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).unique (p.normalized_deriv ht x)
  have measure : (q.u t).probability ν = (p.u t).probability ν :=
    (p.normalized_rep (Ioo_subset_Icc_self ht)).2.2
  rw [ambientSpeed,mabuchiSpeed,vel,measure]

end DarvasPath

/-- Chains can contain a formal identity at an inadmissible vertex. -/
private theorem eq_or_path (hb : b.Smooth) (chain : Chain (b.mabuchiEdge ν) f g r) :
    (f = g ∧ r = 0) ∨
      ∃ p : b.DarvasPath ν, p.φ 0 = f ∧ p.φ 1 = g ∧ p.mabuchiLength = r ∧ p.LevelZero := by
  induction chain with
  | refl => exact .inl ⟨rfl,rfl⟩
  | edge _ e =>
    obtain ⟨p,rfl,rfl,rfl⟩ := e
    obtain ⟨q,eq,hq,len⟩ := p.project hb
    exact .inr ⟨q,congrFun eq 0,congrFun eq 1,len,hq⟩
  | reverse _ ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨p,rfl,rfl,rfl,hp⟩
    · exact .inl ⟨rfl,rfl⟩
    exact .inr (p.reverse_zero hp)
  | append _ _ ih jh =>
    rcases ih with ⟨rfl,rfl⟩|⟨p,start,m₁,rfl,hp⟩
    · rwa [zero_add]
    rcases jh with ⟨rfl,rfl⟩|⟨q,m₂,finish,rfl,hq⟩
    · rw [add_zero]
      exact .inr ⟨p,start,m₁,rfl,hp⟩
    obtain ⟨z,s,t,len,hz⟩ := p.append_zero q hp hq (m₁.trans m₂.symm)
    exact .inr ⟨z,s.trans start,t.trans finish,len,hz⟩

theorem path_of_mabuchiChain (hb : b.Smooth) (hf : f ∈ (Form.metric b).energySlice)
    (c : Chain (b.mabuchiEdge ν) f g r) :
    ∃ p : b.DarvasPath ν, p.φ 0 = f ∧ p.φ 1 = g ∧ p.mabuchiLength = r ∧ p.LevelZero := by
  rcases eq_or_path hb c with ⟨rfl,rfl⟩|path
  · obtain ⟨sf,u,uf,eu⟩ := (Form.mem_energySlice_iff ν).mp hf
    let p := DarvasPath.of_smooth b ν (fun _ => f) (fun _ => u) (fun _ _ => uf)
      (fun i => (sf i).comp contDiffOn_snd fun _ hz => hz.2)
    refine ⟨p,rfl,rfl,le_antisymm ?_ p.mabuchiLength_nonneg,fun _ _ => eu⟩
    have bound := p.mabuchiLength_le (l := 0) (h := 0) fun t ht x => by
      have vel : p.velocity t x = 0 :=
        (hasDerivWithinAt_const t (Icc 0 1) (f x)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      simp [vel]
    simpa using bound
  exact path

end Kahler.ComplexCover.Potential
