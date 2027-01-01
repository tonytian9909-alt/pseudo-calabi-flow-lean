module

public import Kahler.InteriorPath
import Kahler.ChartWeakSecond
import Kahler.ChartTestDifferential
import Kahler.InteriorBalls
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-! # Classical representatives of a continuous Sobolev path

Identify the two weak derivatives on relatively compact open subsets
and pass to a countable cover. The whole domain may have infinite
volume, and no control near its boundary is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set Schauder
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E}

/-- Local uniqueness identifies the entire ordered pair on one full-measure set. -/
theorem ae_eq_derivativePair_of_contDiffOn {f : E → ℝ} {D : E → (E →L[ℝ] ℝ) × Hess E}
    (ho : IsOpen U) (reg : ContDiffOn ℝ 2 f U) (m : MemLp D p (ν.restrict U))
    (grad : HasWeakDifferentialOn ν U f (fun y => (D y).1))
    (hess : HasWeakSecondOn ν U (fun y => (D y).1) (fun y => (D y).2)) :
    D =ᵐ[ν.restrict U] derivativePair f := by
  choose K hk mem sub using fun x : U => exists_compact_subset ho x.property
  have cover : U ⊆ ⋃ x : U, interior (K x) := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem ⟨x,hx⟩⟩
  obtain ⟨J,count,inc⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) cover
  apply ae_restrict_of_ae_restrict_of_subset inc
  rw [ae_restrict_biUnion_iff _ count]
  intro x _
  have cl : closure (interior (K x)) ⊆ K x := closure_minimal interior_subset (hk x).isClosed
  have inside := cl.trans (sub x)
  have compact := (hk x).of_isClosed_subset isClosed_closure cl
  have j : MemLp (derivativePair f) p (ν.restrict (interior (K x))) :=
    memLp_of_continuousOn_closure ν compact fun y hy =>
      (continuousAt_derivativePair (reg.contDiffAt (ho.mem_nhds (inside hy)))).continuousWithinAt
  have s := interior_subset.trans (sub x)
  have n := m.mono_measure (Measure.restrict_mono s le_rfl)
  have r := reg.mono s
  have g := (grad.mono s).ae_eq_lp isOpen_interior
    (hasWeakDirectionalOn_of_c1 ν isOpen_interior (r.of_le (by norm_num))) n.fst j.fst
  have b := ((hess.mono s).congr g Filter.EventuallyEq.rfl).ae_eq_lp isOpen_interior
    (hasWeakSecondOn_of_c1 ν isOpen_interior (r.fderiv_of_isOpen isOpen_interior (by norm_num)))
    n.snd j.snd
  filter_upwards [g,b] with y hy hy'
  exact Prod.ext hy hy'

/-- Project the continuous derivative pair to its two Lᵖ components.
Classical regularity is required separately on each time slice. -/
theorem ContinuousW2pOn.classical_of_contDiffOn {I : Set ℝ} {u : ℝ → E → ℝ}
    (h : ContinuousW2pOn ν U p I u) (ho : IsOpen U)
    (reg : ∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) :
    ∃ (v : I → Lp ℝ p (ν.restrict U)) (g : I → Lp (E →L[ℝ] ℝ) p (ν.restrict U))
      (d : I → Lp (Hess E) p (ν.restrict U)),
      Continuous v ∧ Continuous g ∧ Continuous d ∧ ∀ t : I,
        ⇑(v t) =ᵐ[ν.restrict U] u t ∧
        ⇑(g t) =ᵐ[ν.restrict U] fderiv ℝ (u t) ∧
        ⇑(d t) =ᵐ[ν.restrict U] fderiv ℝ (fderiv ℝ (u t)) := by
  obtain ⟨v,D,cv,cd,rep⟩ := h
  let P := ContinuousLinearMap.fst ℝ (E →L[ℝ] ℝ) (Hess E)
  let Q := ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) (Hess E)
  refine ⟨v, P.compLpL p _ ∘ D, Q.compLpL p _ ∘ D, cv,
    (P.compLpL p _).continuous.comp cd, (Q.compLpL p _).continuous.comp cd, ?_⟩
  intro t
  obtain ⟨e,grad,hess⟩ := rep t
  have pair := ae_eq_derivativePair_of_contDiffOn ho (reg t t.property) (Lp.memLp (D t)) grad hess
  exact ⟨e, (P.coeFn_compLpL (D t)).trans (pair.mono fun _ h => congrArg Prod.fst h),
    (Q.coeFn_compLpL (D t)).trans (pair.mono fun _ h => congrArg Prod.snd h)⟩

end Kahler
