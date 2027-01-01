module

public import PCF.ShortTime.NormalizedLocal
public import PCF.ShortTime.ExponentialGauge

/-! # Chen–Zheng, Theorems 5.1 and 5.3 in the two pressure gauges

The right derivative and the exponential integral constraints include
time zero. The same lifespan works for the two smooth solution maps.
No global a priori estimate or class-preservation assumption enters.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set PCF.ParabolicTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}

namespace CoverChart
variable {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F}
  (c : CoverChart H a ι) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

abbrev ExponentialFamily := SolutionFamily ι (c.ExponentialEvolves ν)

theorem exponential_family (heat : c.FrozenHeat) {u : ℝ → E} {T : ℝ} (ht : 0 < T)
    (sol : c.Evolves ν u (Icc 0 T)) : c.ExponentialFamily ν (u 0) T := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  have expSol := c.to_exponential ν x heat sol
  have h := (c.exponential_cauchy ν x heat).stable_family ht
    (fun _ => c.exponentialEvolves_iff ν x heat _ _) expSol
  rw [(c.changeGauge ν x heat).initial] at h
  exact h

end CoverChart

namespace NormalizedChart

/-- Smooth dependence on little Hölder data, including the weak
velocity. Both families are defined on an open ball about the datum.
The local Lipschitz constants may depend on the gauge. -/
theorem short_time_both (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) (heat : b.RiemannianHeat)
    (sch : Schauder.Lunardi (2*n) β)
    {z : a.cutoffs.Strong β} (adm : z ∈ (chart b ν hd hb hn pos lt).domain) :
    let c := chart b ν hd hb hn pos lt
    ∃ T : ℝ, 0 < T ∧ c.StableFamily ν z T ∧ c.ExponentialFamily ν z T := by
  intro c
  obtain ⟨T,ht,first⟩ := short_time b ν hd hb hn pos lt heat sch adm
  have frozen := frozen b ν hd hb hn pos lt heat sch
  obtain ⟨u,start,sol,_⟩ := first.exists_solution
  exact ⟨T,ht,first,start ▸ c.exponential_family ν frozen ht sol⟩

end NormalizedChart
end PCF.Flow
