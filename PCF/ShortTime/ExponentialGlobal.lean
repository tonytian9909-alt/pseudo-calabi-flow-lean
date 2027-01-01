module

public import PCF.ShortTime.ExponentialLocal
public import PCF.Continuation.ScalarGlobal
public import PCF.ShortTime.GaugePath
import PCF.ShortTime.TimeDilation

/-! # The two scalar lifts of a single global flow

The gauge transformation is valid for the entire forward interval,
including the right derivative at the initial time. Only a finite
primitive is used at each time. A bound on its infinite tail would
require an additional argument.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} (c : CoverChart H a ι) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The derivative of the scalar shift from (7.1) to (5.1) is exactly
the moving mean of the uncentered velocity. This relation involves no
choice of base point or elliptic right inverse. -/
def GaugeRelated (u v : ℝ → E) : Prop :=
  ∃ A : ℝ → ℝ, A 0 = 0 ∧ ∀ t ∈ Ici 0,
    v t = u t + A t • c.unit ∧
    (∀ s, c.metric s (v t) = c.metric s (u t)) ∧
    c.canonicalLog (v t) = c.canonicalLog (u t) ∧
    ∃ p : E, c.lap (u t) p = c.canonicalRicci (u t) - c.family.b.meanScalar ν • ι c.unit ∧
      (∫ x, Real.exp (c.ev x (ι p)) ∂c.family.b.probability ν) = 1 ∧
      HasDerivWithinAt A (c.integralAt ν (u t) (c.scalar (c.canonicalLog (u t) - ι p))) (Ici 0) t

/-- Both lifts are jointly smooth at positive times and depend smoothly
on the strong initial value on each compact time interval. -/
def BothGauges (z : E) (u v : ℝ → E) : Prop :=
  c.GlobalSolution ν z u ∧ c.CenteredEvolves ν u (Ici 0) ∧
    v 0 = z ∧ c.ExponentialEvolves ν v (Ici 0) ∧
    (∀ w, w 0 = z → c.ExponentialEvolves ν w (Ici 0) → EqOn v w (Ici 0)) ∧
    c.GaugeRelated ν u v ∧
    (∀ T : ℝ, 0 < T → c.StableFamily ν z T ∧ c.ExponentialFamily ν z T) ∧
    ∀ i : κ, ContDiffOn ℝ ∞ (fun y : ℝ × (Fin n → ℂ) =>
      c.ev (a.e i y.2) (ι (v y.1))) (Ioi 0 ×ˢ (a.e i).source)

variable {c ν} {z : E} {u : ℝ → E}

/-- Recover the scalar shift at one point by strong time regularity.
There is no need to differentiate the pressure elliptic equation along
the path or extend the initial time derivative to the strong space. -/
theorem GlobalSolution.exponential_smooth (sol : c.GlobalSolution ν z u)
    (heat : c.FrozenHeat) {v : ℝ → E} (target : c.ExponentialEvolves ν v (Ici 0))
    {A : ℝ → ℝ} (shift : ∀ t ∈ Ici 0, v t = u t + A t • c.unit) (i : κ) :
    ContDiffOn ℝ ∞ (fun y : ℝ × (Fin n → ℂ) =>
      c.ev (a.e i y.2) (ι (v y.1))) (Ioi 0 ×ˢ (a.e i).source) := by
  let := c.completeStrong
  let := c.completeWeak
  let x := Classical.arbitrary X
  have smooth {G : Operator E F} (th : G.Theory) {w : ℝ → E} (s : G.Solution w (Ici 0)) :
      ContDiffOn ℝ ∞ w (Ioi 0) := by
    intro t ht
    have reg := th.time_smooth (T := t + 1) (s.restrict Ico_subset_Ici_self)
    exact (reg.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht,lt_add_one t⟩)).contDiffWithinAt
  have du := smooth (c.cauchy ν x heat) ((c.evolves_iff ν x heat u _).mp sol.2.1)
  have dv := smooth (c.exponential_cauchy ν x heat) ((c.exponentialEvolves_iff ν x heat v _).mp target)
  have da : ContDiffOn ℝ ∞ A (Ioi 0) := by
    refine ((c.ev x).contDiff.comp_contDiffOn (ι.contDiff.comp_contDiffOn (dv.sub du))).congr ?_
    intro t ht
    simp only [Function.comp_apply, shift t (le_of_lt ht), add_sub_cancel_left, map_smul,
      c.ev_unit, smul_eq_mul, mul_one]
  refine ((sol.2.2.2 i).add (da.comp contDiffOn_fst (fun _ h => h.1))).congr ?_
  intro y hy
  simp only [Function.comp_apply, shift y.1 (le_of_lt hy.1), map_add, map_smul,
    c.ev_unit, smul_eq_mul, mul_one]

theorem GlobalSolution.both (sol : c.GlobalSolution ν z u) (heat : c.FrozenHeat) :
    ∃ v, c.BothGauges ν z u v := by
  let x := Classical.arbitrary X
  let d := c.changeGauge ν x heat
  have h := (c.evolves_iff ν x heat u _).mp sol.2.1
  refine ⟨d.adjust u,sol,(c.centeredEvolves_iff ν u _).mpr sol.2.1,
    (d.initial u).trans sol.1,(c.exponentialEvolves_iff ν x heat _ _).mpr (d.transfer_global h),
    ?_,?_,?_,?_⟩
  · intro w start eq
    exact d.transfer_unique h (fun v init p => sol.2.2.1 v (init.trans sol.1)
      ((c.evolves_iff ν x heat _ _).mpr p))
      ((c.exponentialEvolves_iff ν x heat _ _).mp eq) (sol.1.trans start.symm)
  · let A := PCF.ParabolicTheory.Energy.total (d.correction ∘ u)
    refine ⟨A,by simp [A],fun t ht => ⟨rfl,?_,d.adjust_density (h.adm ht),?_⟩⟩
    · intro s
      change c.metric s (u t + A t • c.unit) = c.metric s (u t)
      simpa only [neg_smul,sub_neg_eq_add] using c.metric_sub s (u t) (-A t)
    · let r := c.solvable_of_heat ν heat
      let p := (c.exponentialPoisson ν x r).pressure (u t)
      obtain ⟨lap,avg⟩ := (c.exponential_pressure_iff ν x r (h.adm ht) p).mp rfl
      refine ⟨p,lap,avg,?_⟩
      rw [← c.poissonChange_mean ν x r (h.adm ht)]
      exact d.scalar_deriv h ht
  · intro T ht
    have onT := (c.evolves_iff ν x heat u (Icc 0 T)).mpr (h.restrict Icc_subset_Ici_self)
    rw [← sol.1]
    exact ⟨c.stable_family ν heat ht onT,c.exponential_family ν heat ht onT⟩
  · exact sol.exponential_smooth heat ((c.exponentialEvolves_iff ν x heat _ _).mpr
      (d.transfer_global h)) (A := PCF.ParabolicTheory.Energy.total (d.correction ∘ u)) (fun _ _ => rfl)

end PCF.Flow.CoverChart
