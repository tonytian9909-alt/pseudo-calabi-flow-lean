module

public import Kahler.GlobalPrimitive
public import Kahler.AutDifferenceShrink
public import Kahler.IncrementCocycle
public import Kahler.Dbar.DolbeaultCocycle

/-! # The identity component preserves a Kähler class

On each compact overlap lift the local pluriharmonic difference to
holomorphic increments. Their germs are additive on triples. A common
neighbourhood of the identity gives simultaneous lifts on a shrinking.
Solving a scalar Poisson equation and applying Stokes recovers the real
potential. The subgroup argument extends this to the identity component.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set MeasureTheory
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {a : ComplexCover ι κ M} (b : a.Potential)

omit [Fintype κ] in
theorem transition_increments (r : a.Shrink) :
    ∃ F : κ → κ → M → M → ℂ, ∀ i j x,
      x ∈ closure (r.atlas.e i).target ∩ closure (r.atlas.e j).target →
      a.IncrementAt (b.chartValue i - b.chartValue j) (F i j) x := by
  have e (i j : κ) := a.exists_holomorphic_increment
    ((a.e i).open_target.inter (a.e j).open_target)
    (isClosed_closure.isCompact.inter isClosed_closure.isCompact)
    (inter_subset_inter (r.closure_target i) (r.closure_target j))
    (b.chartValue_sub_twice i j) (b.chartValue_sub_hessian i j)
  choose F h using e
  refine ⟨F, fun i j x hx => ?_⟩
  obtain ⟨V,H,op,m,_,d,s,p⟩ := h i j x hx
  exact ⟨V,H,op,m,d,s,p⟩

theorem eventually_dolbeaultPrimitive (r : a.Shrink) :
    ∀ᶠ g : a.Aut₀ in 𝓝 1,
      Nonempty (r.pullForm (b.pullDifference (a.aut₀_hol g))).DolbeaultPrimitive := by
  let K (i : κ) := closure (r.atlas.e i).target
  have hc (i : κ) : IsCompact (K i) := isClosed_closure.isCompact
  obtain ⟨F,hF⟩ := b.transition_increments r
  have pair := eventually_all.mpr fun i : κ => eventually_all.mpr fun j : κ =>
    IncrementAt.eventually_holomorphic ((hc i).inter (hc j)) (hF i j)
  filter_upwards [r.aut₀_eventually_mapsTo,pair,IncrementAt.eventually_cocycle hc hF]
    with g maps lifts triple
  let σ := fun x : M => g • x
  let H := fun i j x => F i j x (σ x)
  have m (i : κ) : MapsTo σ (r.atlas.e i).target (a.e i).target :=
    fun _ hx => maps i (subset_closure hx)
  have d : a.MapsHolomorphically σ := a.aut₀_hol g
  refine ⟨(r.pullForm (b.pullDifference d)).dolbeaultPrimitiveOfCocycle
    (b.chartDifference σ) H (b.chartDifference_regular r d m (by simp) b.smooth)
    (b.chartDifference_gram r d m) ?_ ?_ ?_⟩
  · intro i j y hy hj
    have hi := (r.atlas.e i).map_source hy
    exact (lifts i j _ ⟨subset_closure hi,subset_closure hj⟩).2 i y (r.mem hy) rfl
  · intro i j x hi hj
    rw [b.chartDifference_jump]
    exact (lifts i j x ⟨subset_closure hi,subset_closure hj⟩).1
  · intro i j k x hi hj hk
    exact triple i j k x (subset_closure hi) (subset_closure hj) (subset_closure hk)

end Kahler.ComplexCover.Potential

namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem ClassicalPoisson.aut₀_preserves (solve : b.ClassicalPoisson ν) (hb : b.Smooth) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) := by
  apply aut₀_preserves_of_nhds
  filter_upwards [b.eventually_dolbeaultPrimitive a.shrink] with g hg
  obtain ⟨p⟩ := hg
  exact (b.preservesClass_iff_hessian (a.aut₀_hol g)).mpr
    (solve.global_potential hb (b.pullDifference_localGram (a.aut₀_hol g) hb) a.shrink p)

end Kahler.ComplexCover.Potential
