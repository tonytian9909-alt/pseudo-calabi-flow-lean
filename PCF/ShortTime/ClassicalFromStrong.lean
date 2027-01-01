module

public import PCF.ShortTime.C2Flow
public import PCF.ShortTime.ExponentialLocal
public import Kahler.ChartSchauder
import Mathlib.Tactic.Linarith

/-! # The classical scalar equation up to the first time

Read a strong solution in the exponential gauge in arbitrary local charts.
Only the prescribed weak-space derivative is taken in time. In particular
no interior estimate is used to obtain the full real Hessian at the start.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory


variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (x₀ : X) (heat : c.FrozenHeat) {u : ℝ → E} {I : Set ℝ}

local notation "G" => c.exponentialOperator ν x₀ heat

theorem c2Flow_of_solution (h : (G).Solution u I) :
    C2Flow c.family.b I (c.family.b.meanScalar ν)
      (fun t x => c.ev x (ι (u t))) (fun t x => c.ev x (ι ((G).P (u t))))
      (fun t x => c.ev x ((G).velocity (u t))) := by
  have vel := (c.exponential_cauchy ν x₀ heat).smooth.continuousOn.comp h.cont h.adm
  refine ⟨⟨fun t _ => c.coordinates.regular (u t),?_,?_,fun _ ht => h.adm ht,
    ?_,?_,?_⟩,fun t _ => c.coordinates.regular ((G).P (u t)),?_⟩
  · exact (c.lower.continuous_ev.comp_continuousOn continuousOn_snd).clm_apply
      (ι.continuous.comp_continuousOn (h.cont.comp continuousOn_fst mapsTo_fst_prod))
  · exact fun i => c.coordinates.continuous_hessian h.cont (i := i) (Subset.rfl)
  · exact (c.lower.continuous_ev.comp_continuousOn continuousOn_snd).clm_apply
      (vel.comp continuousOn_fst mapsTo_fst_prod)
  · exact fun t ht x => (c.ev x).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
  · intro t ht x
    change c.ev x (c.canonicalLog (u t) - ι ((G).P (u t))) = _
    rw [map_sub,c.canonicalLog_apply (h.adm ht)]
  · intro t ht i y hy
    let s : Site a := ⟨i,y,hy⟩
    have e := c.exponential_pressure_at ν x₀ (c.solvable_of_heat ν heat) (h.adm ht) s
    rw [c.metric_affine] at e
    exact e

include heat in
/-- Restart the strong initial value problem at any prescribed time. -/
theorem classical_from_initial {z : E} (hz : z ∈ c.domain) (s : ℝ) :
    ∃ T > s, ∃ (u : ℝ → E) (P v : ℝ → X → ℝ),
      u s = z ∧ c.ExponentialEvolves ν u (Icc s T) ∧
      C2Flow c.family.b (Icc s T) (c.family.b.meanScalar ν)
        (fun t x => c.ev x (ι (u t))) P v ∧
      ∀ t ∈ Icc s T, (∫ x, Real.exp (P t x) ∂c.family.b.probability ν) = 1 := by
  obtain ⟨r,hr,L,hL,start⟩ := c.local_existence ν heat hz
  obtain ⟨p,init,sol,_⟩ := start z (Metric.mem_ball_self hr)
  obtain ⟨u,hu,su,_⟩ := (c.exponential_family ν heat hL sol).exists_solution
  have m : MapsTo (-s + ·) (Icc s (s+L)) (Icc 0 L) := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := ((c.exponentialEvolves_iff ν x heat _ _).mp su).translate m
  refine ⟨s+L,lt_add_of_pos_right s hL,_,_,_,?_,
    (c.exponentialEvolves_iff ν x heat _ _).mpr h,c.c2Flow_of_solution ν x heat h,?_⟩
  · simp only [neg_add_cancel,hu,init]
  · intro t ht
    exact ((c.exponential_pressure_iff ν x (c.solvable_of_heat ν heat)
      (h.adm ht) _).mp rfl).2

end PCF.Flow.CoverChart
