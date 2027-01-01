module

public import PCF.Stability.Projection.NormalizedOrbitCompact
public import PCF.Stability.Projection.RechartOrbitCompact
public import PCF.Flow.OriginalReferences
public import Kahler.FormConstantScalar
import Mathlib.Tactic.NormNum

/-! # Compact orbit covers on the original Kähler class

The analytic constants are taken on one fixed refinement. The
representative, the distance and the covering set survive the return to
the original atlas. No minimizing property of the K-energy is used.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory NormalizedChart

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {hb : b.Smooth}

namespace GlobalReferences
variable {β q : ℝ} (ref : GlobalReferences b hb β q) (hn : 0 < n)
  (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q) (hgap : β < 1 - 2 * (n : ℝ) / q)
include ref hn hd ν pos lt

theorem orbit_preserves : ∀ g : a.ballRefinement.Aut₀, b.onBalls.PreservesClass (fun x => g • x) :=
  preserves_class b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ref.spatial (fun h => (ref.curveHeat hn hd h).onBalls) (ref.lunardi.complex hn pos lt)

include hq hgap

theorem orbit_compact (lo : Kahler.External.DarvasLower b ν)
    (rigid : Kahler.External.CscKUniquenessIn b) (l : State b ν)
    (crit : ((family b ν).u l).ConstantScalar) :
    (Form.metric b).CompactOrbitBalls l.val := by
  let r := a.ballRechart
  have preserves := ref.orbit_preserves hn hd ν pos lt
  apply (rechart_compactOrbitBalls_state r l).mp
  exact compactOrbitBalls ν hd.onBalls hb.onBalls hn pos lt (rechartState ν r b l)
    ((rechart_cscK ν r l).mpr crit) preserves ((r.darvasLower_iff b ν).mpr lo)
    (rigid.rechart r hb) a.ballRefinement_inside a.ballRefinement_unit
    (ref.data hn hd ν pos lt hq hgap) (ref.estimates hn hd ν pos lt hq hgap)

end GlobalReferences

variable {G : a.Form} (h : G.LocallyKahler)

theorem darvasLower_of_form [ConnectedSpace X] (hn : 0 < n) (distance : G.unitWedge.DarvasPathBound) :
    Kahler.External.DarvasLower h.potential volume := by
  have cmp := Form.DarvasComparison.of_unitWedge h.smooth
    (Form.darvasPathBound_iff_unit.mp (h.darvasPathBound distance))
  exact cmp.lower (volume : Measure (Fin n → ℂ)) (by simpa using hn) h.smooth

/-- Compactness for the orbit through the reference metric. The two
external comparisons are stated on the original form. -/
theorem compact_orbit_of_form (hn : 0 < n) (crit : G.ConstantScalar)
    (ref : GlobalReferences h.potential h.smooth)
    (hd : h.potential.BackgroundDistance)
    (distance : G.unitWedge.DarvasPathBound) (rigidity : G.BermanUniqueness) :
    G.CompactOrbitBalls 0 := by
  let := hd.connected
  have cs := (h.constantScalar_iff h (u := h.potential) (fun _ _ hy => h.metric hy)).mp crit
  have rigid := (h.bermanUniqueness (ref.poisson hn hd volume) rigidity).inClass
    (by simpa using hn)
  apply (h.compactOrbitBalls_iff (f := 0) (fun _ => contDiffOn_const)).mp
  exact ref.orbit_compact hn hd volume (by norm_num) (by norm_num)
    (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
    (darvasLower_of_form h hn distance) rigid (origin h.potential volume)
    (origin_constantScalar h.potential volume cs)

end PCF.Flow
