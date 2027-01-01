module

public import PCF.Flow.CoverModel
public import PCF.CkAlphaEstimate.CoordinateChange
public import PCF.CkAlphaEstimate.Endpoint
import Mathlib.Tactic.Linarith

/-! # Interior regularity in a fixed chart by local translations

All parameters are static. Near zero the action evaluates at the displaced
point. A different family of changes of variables may be used at each point.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Function Filter
open scoped ContDiff Topology

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]
  [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log))

def Translations : Prop :=
  ∀ i y, y ∈ (a.e i).source → ∃ R : P.CoordinateChange ι log (Fin n → ℂ),
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ v, c.ev (a.e i y) (ι (R.act b v)) =
      c.ev (a.e i (y+b)) (ι v)

namespace Translations
variable {c} (tr : c.Translations)
include tr

theorem smooth_log [Nonempty X] : ContDiffOn ℝ ∞ log P.U := by
  obtain ⟨R,_⟩ := tr _ _ (a.point_mem (Classical.arbitrary X))
  exact R.smooth_log

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]

theorem interior (th : (P.evolution ι log).Theory) {u : ℝ → E} {T : ℝ}
    (sol : (P.evolution ι log).Solution u (Ico 0 T)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ioo 0 T ×ˢ (a.e i).source) := by
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  obtain ⟨R,h⟩ := tr i y hy
  let q := fun z : ℝ × (Fin n → ℂ) => (z.1,z.2-y)
  have dq : ContDiffAt ℝ ∞ q (t,y) := contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have diff := R.pullback.interior th sol ht
  rw [show (t,0) = q (t,y) by simp [q]] at diff
  have smooth := ((c.ev (a.e i y)).comp ι).contDiff.contDiffAt.comp (t,y) (diff.comp (t,y) dq)
  apply ContDiffAt.contDiffWithinAt
  refine smooth.congr_of_eventuallyEq ?_
  have near := dq.snd.continuousAt.tendsto
  change Tendsto (fun z : ℝ × (Fin n → ℂ) => z.2-y) (𝓝 (t,y)) (𝓝 (y-y)) at near
  rw [sub_self] at near
  filter_upwards [near.eventually h] with z hz
  simpa only [add_sub_cancel] using! (hz (u z.1)).symm

/-- The right endpoint in Chen–Zheng 5.38 is included only for a path
already defined there. The local restart uses that endpoint itself. -/
theorem through_end (th : (P.evolution ι log).Theory) {u : ℝ → E} {T : ℝ} (ht : 0 ≤ T)
    (sol : (P.evolution ι log).Solution u (Icc 0 T)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ioc 0 T ×ˢ (a.e i).source) :=
  th.ready.smooth_through_end (fun v y => c.ev (a.e i y) (ι v)) (a.e i).source
    (fun _ _ _ h => tr.interior th (h.restrict Ico_subset_Icc_self) i) ht sol

/-- A solution on [ε,T] is smooth on [2ε,T] as in Chen–Zheng 5.37. -/
theorem after_wait (th : (P.evolution ι log).Theory) {u : ℝ → E} {ε T : ℝ}
    (he : 0 < ε) (ht : 2*ε ≤ T) (sol : (P.evolution ι log).Solution u (Icc ε T)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Icc (2*ε) T ×ˢ (a.e i).source) := by
  have m : MapsTo (ε + ·) (Icc (0:ℝ) (T-ε)) (Icc ε T) := by
    intro r hr
    constructor <;> linarith only [hr.1,hr.2]
  have reg := tr.through_end th (by linarith : 0 ≤ T-ε) (sol.translate m) i
  have back : MapsTo (fun r => r-ε) (Icc (2*ε) T) (Ioc 0 (T-ε)) := by
    intro r hr
    constructor <;> linarith only [hr.1,hr.2,he]
  refine (reg.comp ((contDiffOn_id.sub contDiffOn_const).prodMap contDiffOn_id)
    (fun p hp => ⟨back hp.1,hp.2⟩)).congr ?_
  intro z hz
  change _ = c.ev (a.e i z.2) (ι (u (ε + (z.1-ε))))
  rw [add_sub_cancel]

end Translations
end PCF.Flow.CoverModel
