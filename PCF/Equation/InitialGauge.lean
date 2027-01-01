module

public import PCF.Equation.Charts.CoverSlice
public import PCF.Equation.Charts.CoordinateShift
import Mathlib.Tactic.Abel

/-! # Energy normalization of arbitrary admissible strong coordinates

The complex Hessian is unchanged by a real constant. Extend the
Aubin–Mabuchi shift law by continuity inside the admissible set,
before constructing any solution.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
def normalize [CompleteSpace E] (c : CoverModel H a ν (P.evolution ι log)) (u : E) :=
  u - c.energy u • P.one

variable [CompleteSpace E] [CompleteSpace F]
namespace SliceGeometry
variable (s : c.SliceGeometry) {u : E}

include s

theorem unit_eq : P.one = c.unit := by
  apply c.coordinates.injective
  exact c.sep _ _ fun x => (s.unit x).trans (c.ev_unit x).symm

theorem read_sub (u : E) (k : ℝ) :
    ⇑(c.read (ι (u - k • P.one))) = fun x => c.ev x (ι u) - k := by
  rw [s.unit_eq]
  exact funext (c.ev_sub u k)

theorem metric_sub (x : Site a) (u : E) (k : ℝ) :
    c.metric x (u - k • P.one) = c.metric x u := by
  rw [s.unit_eq, c.metric_sub]

theorem sub_mem (hu : u ∈ P.U) (k : ℝ) : u - k • P.one ∈ P.U := by
  rw [s.unit_eq]
  exact c.domain_eq.symm.subset (c.sub_mem (c.domain_eq.subset hu) k)

theorem energy_sub (hu : u ∈ P.U) (k : ℝ) :
    c.energy (u - k • P.one) = c.energy u - k := by
  have ct : ContinuousOn c.energy P.U := c.extension.choose_spec.1
  have first : ContinuousOn (fun v => c.energy (v - k • P.one)) P.U :=
    ct.comp (continuous_id.sub continuous_const).continuousOn (fun _ h => s.sub_mem h k)
  have cont := first.sub (ct.sub (continuousOn_const (c := k)))
  apply sub_eq_zero.mp
  apply ((cont _ hu).mono (show c.geometricDomain ⊆ P.U from fun _ h => h.1)).eq_const_of_mem_closure
    (c.dense hu)
  rintro v ⟨hv,g,rep,_⟩
  have data : c.family.b.Represents (g.shift k) (c.read (ι (v - k • P.one))) := by
    rw [s.read_sub]
    exact rep.shift k
  apply sub_eq_zero.mpr
  change c.energy (v - k • P.one) = c.energy v - k
  have value := c.extension.choose_spec.2.1
  rw [show c.energy (v - k • P.one) = _ from value _ (s.sub_mem hv k) _ data,
    show c.energy v = _ from value _ hv _ rep,s.read_sub]
  exact rep.aubinMabuchi_shift a.cutoffs ν k

theorem normalize_mem (hu : u ∈ P.U) : c.normalize u ∈ P.U :=
  s.sub_mem hu _

theorem energy_normalize (hu : u ∈ P.U) : c.energy (c.normalize u) = 0 :=
  (s.energy_sub hu _).trans (sub_self _)

theorem normalize_sub (hu : u ∈ P.U) (k : ℝ) :
    c.normalize (u - k • P.one) = c.normalize u := by
  rw [normalize,normalize,s.energy_sub hu,sub_smul]
  abel

theorem normalize_eq_iff (hu : u ∈ P.U) {k : ℝ} :
    c.energy (u - k • P.one) = 0 ↔ c.energy u = k := by
  rw [s.energy_sub hu,sub_eq_zero]

omit s [CompleteSpace F] in
theorem continuous_normalize : ContinuousOn c.normalize P.U :=
  continuousOn_id.sub (c.extension.choose_spec.1.smul continuousOn_const)

end SliceGeometry
end PCF.Flow.CoverModel

