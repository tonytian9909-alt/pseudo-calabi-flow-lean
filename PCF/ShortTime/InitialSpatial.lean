module

public import PCF.ShortTime.InitialOrbit
public import PCF.Equation.Poisson.CanonicalFlow
public import PCF.CkAlphaEstimate.StaticParameter
public import Kahler.SpatialPath

/-! # Spatial derivatives of a solution and its velocity at time zero

Fix a spatial displacement on the entire interval. For smooth initial
data its action on the trace is smooth in the strong norm. The transformed
path equation then gives derivatives in the uniform path norm.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set Filter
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

theorem ChartCoefficients.spatial (laws : c.ChartCoefficients)
    (one : ∀ x, c.ev x (ι P.one) = 1) (th : (P.evolution ι log).Theory)
    (sol : (P.evolution ι log).Solution u (Icc 0 T)) (ht : 0 < T)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) :
    a.SpatiallySmoothOn (fun t x => c.ev x (ι (u t))) (Icc 0 T) ∧
    a.SpatiallySmoothOn (fun t x => c.ev x ((P.evolution ι log).velocity (u t))) (Icc 0 T) := by
  constructor <;> intro i y hy <;>
    let t := chartTranslation (a.e i) y hy
  · obtain ⟨co⟩ := laws i y hy
    have start := Stable.smooth_initial c t co one (u 0) init
    obtain ⟨w,reg,eq⟩ := (Stable.change c t co one).pullback.static_path th sol ht start
    let L := (c.strongEval (a.e i y)).compLeftContinuous ℝ ↥(Icc (0:ℝ) T)
    refine ⟨L ∘ w,L.contDiff.contDiffAt.comp _ reg,?_⟩
    filter_upwards [eq,t.local_eq] with b hb localEq r
    change c.ev _ (ι (w b r)) = _
    rw [hb]
    exact (Stable.act_eval c t b (u r) _).trans (congrArg (fun x => c.ev x (ι (u r))) localEq)
  · obtain ⟨co⟩ := laws i y hy
    have start := Stable.smooth_initial c t co one (u 0) init
    obtain ⟨w,reg,eq⟩ := (Stable.change c t co one).pullback.static_velocity th sol ht start
    let L := (c.ev (a.e i y)).compLeftContinuous ℝ ↥(Icc (0:ℝ) T)
    refine ⟨L ∘ w,L.contDiff.contDiffAt.comp _ reg,?_⟩
    filter_upwards [eq,t.local_eq] with b hb localEq r
    change c.ev _ (w b r) = _
    rw [hb]
    exact (Stable.target_eval c t b ((P.evolution ι log).velocity (u r)) _).trans
      (congrArg (fun x => c.ev x ((P.evolution ι log).velocity (u r))) localEq)

end CoverModel

namespace CoverChart
variable [Nonempty X] {c : CoverChart H a ι}

/-- The hypotheses used here are local in time. Neither an interior
estimate nor an a priori bound on the initial velocity is required. -/
theorem Evolves.spatial (sol : c.Evolves ν u (Icc 0 T)) (ht : 0 < T)
    (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) :
    a.SpatiallySmoothOn (fun t x => c.ev x (ι (u t))) (Icc 0 T) := by
  let := c.completeStrong
  let := c.completeWeak
  let x := Classical.arbitrary X
  have laws := c.canonicalCoefficients ν x smooth (c.solvable_of_heat ν heat)
  exact (laws.spatial c.ev_unit (c.cauchy ν x heat)
    ((c.evolves_iff ν x heat _ _).mp sol) ht init).1

theorem Evolves.global_spatial (sol : c.Evolves ν u (Ici 0))
    (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (init : a.SmoothScalar (fun x => c.ev x (ι (u 0)))) (ht : 0 < T) :
    a.SpatiallySmoothOn (fun t x => c.ev x (ι (u t))) (Icc 0 T) := by
  let x := Classical.arbitrary X
  have path := (c.evolves_iff ν x heat _ _).mp sol
  exact ((c.evolves_iff ν x heat _ _).mpr (path.restrict Icc_subset_Ici_self)).spatial
    ht smooth heat init

end CoverChart
end PCF.Flow
