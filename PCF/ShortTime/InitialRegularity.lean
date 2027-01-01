module

public import PCF.ShortTime.InitialSpatial
public import PCF.CkAlphaEstimate.MixedParameter
public import PCF.CkAlphaEstimate.TimeBootstrap
public import Kahler.SpatialOrbit
public import Kahler.JointPath

/-! # Smoothness up to the initial time for smooth data

A fixed translation gives the first closed-interval spatial estimates.
At every successive order use the conjugated velocity, then lift the
weak derivative to a continuous strong path. The interval and the
Hölder exponent stay fixed throughout this induction.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set Function Filter
open scoped ContDiff Topology

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {ι : E →L[ℝ] F} {T : ℝ} {u : ℝ → E}

namespace CoverModel
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {log : E → F}
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {c : CoverModel H a ν (P.evolution ι log)}

local notation "sT" => Icc (0:ℝ) T
local notation "G" => P.evolution ι log

theorem ChartCoefficients.velocity_derivatives (laws : c.ChartCoefficients)
    (one : ∀ x, c.ev x (ι P.one) = 1) (th : (G).Theory)
    (sol : (G).Solution u sT) (ht : 0 < T)
    (m : ℕ) (du : ContDiffOn ℝ m u sT)
    (reg : ∀ j ≤ m, a.SpatiallySmoothOn
      (fun t x => c.ev x (ι (iteratedDerivWithin j u sT t))) sT) :
    a.SpatiallySmoothOn (fun t x => c.ev x
      (iteratedDerivWithin m ((G).velocity ∘ u) sT t)) sT := by
  intro i y hy
  let t := chartTranslation (a.e i) y hy
  obtain ⟨co⟩ := laws i y hy
  let R := Stable.change c t co one
  have paths (j : ℕ) (hj : j ≤ m) :
      SmoothPathAt (fun b r => R.act b (iteratedDerivWithin j u sT r)) sT 0 := by
    let w := iteratedDerivWithin j u sT
    have continuous : ContinuousOn w sT :=
      du.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc ht)
    let v (b : Fin n → ℂ) : C(↥sT,E) := ⟨fun r => R.act b (w r),
      (R.act b).continuous.comp (continuousOn_iff_continuous_domRestrict.mp continuous)⟩
    exact ⟨v,c.coordinates.smooth_path_orbit c.distance.chartBiLip (reg j hj) t
      (v := v) (fun b r => Stable.act_eval c t b (w r)),Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨w,dw,eq⟩ := R.velocity_deriv (uniqueDiffOn_Icc ht) sol.adm th.smooth du paths
  let L := (c.ev (a.e i y)).compLeftContinuous ℝ ↥sT
  refine ⟨L ∘ w,L.contDiff.contDiffAt.comp _ dw,?_⟩
  filter_upwards [eq,t.local_eq] with b hb move r
  let v := iteratedDerivWithin m ((G).velocity ∘ u) sT r
  change c.ev _ (w b r) = _
  rw [hb]
  exact (Stable.target_eval c t b v _).trans (congrArg (fun x => c.ev x v) move)

theorem ChartCoefficients.smooth_time (laws : c.ChartCoefficients)
    (one : ∀ x, c.ev x (ι P.one) = 1) (th : (G).Theory)
    (sol : (G).Solution u sT) (ht : 0 < T)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) :
    (∀ m, a.SpatiallySmoothOn (fun t x => c.ev x (ι (iteratedDerivWithin m u sT t))) sT) ∧
    ContDiffOn ℝ ∞ u sT := by
  let spatial := fun w : ℝ → F => a.SpatiallySmoothOn (fun t x => c.ev x (w t)) sT
  refine sol.time_bootstrap (R := fun v => spatial (ι ∘ v)) (S := spatial)
    ht c.injective th.smooth (laws.spatial one th sol ht init).1 ?_ ?_
    (laws.velocity_derivatives one th sol ht)
  · intro v w h eq
    exact ComplexCover.SpatiallySmoothOn.congr h (fun t ht => by rw [comp_apply,eq ht]; rfl)
  · intro w h
    obtain ⟨v,ct,e⟩ := c.coordinates.lift_spatial c.distance.chartBiLip h
    exact ⟨v,ComplexCover.SpatiallySmoothOn.congr h (fun t hp => (funext (e t hp)).symm),
      ct,fun t hp => c.sep _ _ (e t hp)⟩

theorem ChartCoefficients.joint (laws : c.ChartCoefficients)
    (one : ∀ x, c.ev x (ι P.one) = 1) (th : (G).Theory)
    (sol : (G).Solution u sT) (ht : 0 < T)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (sT ×ˢ (a.e i).source) := by
  obtain ⟨spatial,time⟩ := laws.smooth_time one th sol ht init
  let v := fun m t y => c.ev (a.e i y) (ι (iteratedDerivWithin m u sT t))
  have joint := contDiffOn_uncurry_of_time_derivatives ht (a.e i).open_source
    (u := v) (fun m => spatial m i)
  suffices h : ContDiffOn ℝ ∞ (uncurry (v 0)) (sT ×ˢ (a.e i).source) by
    simpa only [v, iteratedDerivWithin_zero] using! h
  apply joint
  intro m y _ t h
  have d := (time.differentiableOn_iteratedDerivWithin
    (m := m) (by simp) (uniqueDiffOn_Icc ht) t h).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at d
  exact (c.strongEval (a.e i y)).hasFDerivAt.comp_hasDerivWithinAt t d

end CoverModel

namespace CoverChart
variable [Nonempty X] {c : CoverChart H a ι}

theorem Evolves.smooth_closed (sol : c.Evolves ν u (Icc 0 T)) (ht : 0 < T)
    (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Icc 0 T ×ˢ (a.e i).source) := by
  let := c.completeStrong
  let := c.completeWeak
  let x := Classical.arbitrary X
  have laws := c.canonicalCoefficients ν x smooth (c.solvable_of_heat ν heat)
  exact laws.joint c.ev_unit (c.cauchy ν x heat)
    ((c.evolves_iff ν x heat _ _).mp sol) ht init i

theorem Evolves.smooth_global (sol : c.Evolves ν u (Ici 0))
    (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ici 0 ×ˢ (a.e i).source) := by
  let x := Classical.arbitrary X
  have path := (c.evolves_iff ν x heat _ _).mp sol
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  obtain ⟨T,hT⟩ := exists_gt t
  have pos : 0 < T := lt_of_le_of_lt ht hT
  have r : c.Evolves ν u (Icc 0 T) :=
    (c.evolves_iff ν x heat _ _).mpr (path.restrict Icc_subset_Ici_self)
  apply (r.smooth_closed pos smooth heat init i (t,y) ⟨⟨ht,hT.le⟩,hy⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuousAt_fst.preimage_mem_nhds (gt_mem_nhds hT))]
    with p hp h
  exact ⟨⟨hp.1,le_of_lt h⟩,hp.2⟩

end CoverChart

end PCF.Flow
