module

public import PCF.Flow.BackgroundProblem
public import PCF.Properness.IntrinsicProper
public import Kahler.RateCongruence
import Mathlib.Tactic.NormNum

/-! # Existence and convergence for a single initial metric

The fixed analytic references are independent of the path. The
convergence theorem applies to any smooth solution at constant energy,
including the normalized solution already obtained without properness.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart Set

section Path
variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {U V : ℝ → X → ℝ} {E : ℝ}

theorem CscKLimitOn.congr {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
    {starts : Set ℝ} (h : CscKLimitOn b ν U E starts) (sub : starts ⊆ Ici 0)
    (e : EqOn U V (Ici 0)) : CscKLimitOn b ν V E starts := by
  obtain ⟨ψ,v,p,sm,reg,csc,z,δ,pos,rate⟩ := h
  exact ⟨ψ,v,p,sm,reg,csc,z,δ,pos,fun s hs =>
    (rate s hs).congr (e.mono (Ici_subset_Ici.mpr (sub hs)))⟩

variable [CompactSpace X] [Nonempty X] {hb : b.Smooth}

/-- Convergence on the given path, with its original energy and time variable. -/
theorem GlobalReferences.limit (ref : GlobalReferences b hb) (hn : 0 < n)
    (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (extra : LimitReferences b) (proper : ProperEnergy b ν)
    (path : CurvaturePath b ν U (Ici 0)) (level : EnergyLevel b ν U (Ici 0) E) :
    CovariantLimit b ν U E := by
  obtain ⟨u₀,_,eq⟩ := path.equation 0 self_mem_Ici
  have rep := eq.represented
  have sm := path.slice self_mem_Ici
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  let := hd.connected
  let est := ref.lunardi.complex hn pos lt
  let curve := ref.curveHeat hn hd
  have gain := ref.potentialEstimate hn hd ν
  have moving := ref.sobolev.estimates a.cutoffs ν hb (Fintype.card_fin n) hn
  have preserves := preserves_on_original ν hd hb hn pos lt curve est ref.spatial
  obtain ⟨_,_,_,uniq,conv⟩ := original_convergence ν hd hb hn pos lt curve est
    moving.1 moving.2 (exponents hn).1 (gap hn) ref.spatial gain
    ((extra.darvas hb).lower ν (by simpa using hn) hb) (extra.minimum.inClass ν (by simpa using hn))
    (extra.rigidity.inClass (by simpa using hn))
    (by apply (CoverModel.staticEstimates_iff _).mpr; exact ref.envelopes) rep
  have h := conv ((properEnergy_iff_isProper ν preserves hd.connected).mp proper)
  rw [startTimes_smooth sm,level 0 self_mem_Ici u₀ rep] at h
  exact (h.congr Subset.rfl ((uniq sm).2 U (path.classical level))).covariant hb path

end Path

variable {X κ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {G : a.Form} (K : G.IsKahler)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {H : a.Form} (L : H.IsKahler) (same : Nonempty (H.diff G).DeRhamPrimitive)
  (hn : 0 < n)

include L same hn in
/-- Theorem 6.5 with the background references chosen before the initial datum. -/
theorem global_metric :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth →
      ∃ U, UniqueMetricFlow h ν H U ∧ FormSolution h ν (U 0) U := by
  intro h
  let := h.potential.chartMetric
  intro b ref
  have hd := b.chartMetric_background
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  have heat := ref.heat hn hd
  have est := ref.lunardi.complex hn pos lt
  obtain ⟨φ,sm,eq,_,rep,zero⟩ := initial_of_metric K ν L same hn pos lt heat est
  obtain ⟨U,geo,klass⟩ := ref.global hn hd ν rep
  have flow := UniqueMetricFlow.of_classical hd hn pos lt eq rep zero heat est
    (klass (h.compatible.smoothScalar_iff.mpr sm)).1
  refine ⟨U,flow,?_⟩
  rw [geo.initial]
  exact formSolution_of_geometric h ν geo

include L same hn in
/-- Theorems 6.5 and 6.6. The solution is fixed before any assumptions
specific to convergence are introduced. -/
theorem global_and_limit :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth →
      ∃ U, UniqueMetricFlow h ν H U ∧ FormSolution h ν (U 0) U ∧
        (LimitReferences b → ProperEnergy b ν → CovariantLimit b ν U 0) := by
  intro h
  let := h.potential.chartMetric
  intro b ref
  obtain ⟨U,flow,sol⟩ := global_metric K ν L same hn ref
  exact ⟨U,flow,sol,fun extra proper =>
    ref.limit hn b.chartMetric_background ν extra proper flow.path flow.normalized⟩

end PCF.Flow
