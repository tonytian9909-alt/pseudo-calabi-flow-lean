module

public import Kahler.WeakMollify
public import Kahler.HolomorphicMollify
import Kahler.CauchyRiemann
import Mathlib.Tactic.Linarith

/-! # Weyl's lemma for the weak Cauchy–Riemann equations

Truncation on one closed coordinate ball produces globally integrable
data. On the concentric half ball the small mollifications only see
the original weak solution. The representative is obtained locally
and then glued on the entire open set.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology Set Metric

/-- Local representatives agree everywhere on overlaps because the
measure gives positive mass to every nonempty open set. A countable
subcover then suffices to recover the original function almost everywhere. -/
theorem glue_holomorphic_representatives {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {U : Set E} {u : E → ℂ}
    (loc : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f, (∀ y ∈ V, ContDiffAt ℂ 2 f y) ∧ f =ᵐ[μ.restrict V] u) :
    ∃ g, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧ g =ᵐ[μ.restrict U] u := by
  classical
  choose V op mem sub f reg eq using fun x : U => loc x x.property
  have cont (x) : ContinuousOn (f x) (V x) :=
    fun y hy => (reg x y hy).continuousAt.continuousWithinAt
  have agree (x y : U) : EqOn (f x) (f y) (V x ∩ V y) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((op x).inter (op y))
      ((cont x).mono inter_subset_left) ((cont y).mono inter_subset_right)
    exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (eq x))
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right (eq y).symm)
  let g (y : E) := if h : y ∈ U then f ⟨y,h⟩ y else 0
  have local_eq (x : U) : EqOn g (f x) (V x) := by
    intro y hy
    rw [show g y = f ⟨y,sub x hy⟩ y from dite_eq_left (sub x hy)]
    exact agree ⟨y,sub x hy⟩ x ⟨mem _,hy⟩
  refine ⟨g,fun y hy => ?_,?_⟩
  · let x : U := ⟨y,hy⟩
    exact (reg x y (mem x)).congr_of_eventuallyEq
      ((op x).eventually_mem (mem x) |>.mono fun _ ha => local_eq x ha)
  · obtain ⟨s,hs,cov⟩ := TopologicalSpace.isOpen_iUnion_countable V op
    have inc : U ⊆ ⋃ x ∈ s, V x := by
      rw [cov]
      exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem _⟩
    apply ae_restrict_of_ae_restrict_of_subset inc
    refine (ae_eq_restrict_biUnion_iff V hs g u).mpr fun x _ => ?_
    filter_upwards [ae_restrict_mem (op x).measurableSet,eq x] with y hy e
    exact (local_eq x hy).trans e

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weak equations on an arbitrary open coordinate domain admit a
holomorphic representative, with no boundary integrability condition. -/
theorem WeakHolomorphic.representative {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℂ} (h : WeakHolomorphic ν U u)
    (op : IsOpen U) (hn : 0 < Fintype.card ι) :
    ∃ g, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧ g =ᵐ[ν.restrict U] u := by
  have := Fintype.card_pos_iff.mp hn
  apply glue_holomorphic_representatives
  intro x hx
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let K := closedBall x r
  let V := ball x (r/2)
  have inc : V ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_lt_self hr).le)
  let f := K.indicator u
  have int : Integrable f ν :=
    (h.1.integrableOn_compact_subset sub (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have eq : EqOn f u K := fun _ hy => indicator_of_mem hy _
  have hol (b : ContDiffBump (0 : ι → ℂ)) (small : b.rOut ≤ r/2) :
      ∀ y ∈ V, ContDiffAt ℂ 2 (Mollify.smooth ν b f) y := by
    refine holomorphic_of_dbar_zero isOpen_ball (Mollify.smooth_contDiff ν b int) ?_
    intro y hy
    have fits : closedBall y b.rOut ⊆ K :=
      closedBall_subset_closedBall' (by linarith only [small,mem_ball.mp hy])
    exact h.dbar_smooth op int b (fits.trans sub) (eq.mono fits)
  obtain ⟨g,reg,ae⟩ := holomorphic_of_mollifications int isOpen_ball (half_pos hr) hol
  refine ⟨V,isOpen_ball,mem_ball_self (half_pos hr),inc.trans sub,g,reg,ae.trans ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact eq (inc hy)

end Kahler
