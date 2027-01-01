module

public import Kahler.Pluripotential.WeakLeviPSH
public import Kahler.Pluripotential.WeakLeviLimit
public import Kahler.LeviMeasure
import Kahler.Pluripotential.PSHMollify
import Kahler.MollifyLocal

/-! # Continuous plurisubharmonic functions on open sets

Harmonic comparison on complex lines, positivity on nonnegative tests
and positive directional Levi measures are equivalent. The forward
direction uses only translates inside the domain. In particular the
smooth approximations need not come from global potentials.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Set
open scoped ContDiff Topology

/-- A single neighborhood works at all accuracies. Only this neighborhood
carries the comparison condition, even though the cutoff gives a globally
smooth function. -/
theorem ContinuousPSHOn.smooth_approximation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {U K : Set E} {u : E → ℝ}
    (p : ContinuousPSHOn U u) (op : IsOpen U) (ck : IsCompact K) (sub : K ⊆ U) :
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ContinuousPSHOn V g ∧
        ∀ x ∈ V, |g x - u x| ≤ ε := by
  let := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨L,cl,near,lu,approx⟩ := Mollify.local_approximation ν p.cont op ck sub
  refine ⟨interior L,isOpen_interior,near,interior_subset.trans lu,?_⟩
  intro ε he
  obtain ⟨b,f,hf,room,sm,close⟩ := approx ε he
  exact ⟨_,sm,(p.mollify ν cl b hf room).mono interior_subset,
    fun x hx => close x (interior_subset hx)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℝ}

theorem ContinuousPSHOn.weak (p : ContinuousPSHOn U u) (op : IsOpen U) :
    ContinuousWeakPSHOn ν U u := by
  refine ⟨p.cont,?_⟩
  intro v g hg compact sub pos
  obtain ⟨V,ov,inc,_,approx⟩ := p.smooth_approximation ν op compact.isCompact sub
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f sm cmp close using fun n => approx (r n) (hr n)
  have conv : TendstoUniformlyOn f u atTop V := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn x hx
    rw [dist_comm,Real.dist_eq]
    exact (close n x hx).trans_lt hn
  have weak : ContinuousWeakPSHOn ν V u :=
    .of_locally_uniform (fun n => (cmp n).weak_of_classical ν ov
      ((sm n).of_le (by simp)).contDiffOn) conv.tendstoLocallyUniformlyOn
  exact weak.nonneg v g hg compact inc pos

theorem continuousPSHOn_iff_weak (op : IsOpen U) :
    ContinuousPSHOn U u ↔ ContinuousWeakPSHOn ν U u :=
  ⟨fun p => p.weak ν op, fun h => h.psh op⟩

theorem continuousPSHOn_iff_leviMeasures (op : IsOpen U) :
    ContinuousPSHOn U u ↔ HasLeviMeasures ν U u :=
  ⟨fun p => (p.weak ν op).measures op, fun h => h.weak.psh op⟩

end Kahler
