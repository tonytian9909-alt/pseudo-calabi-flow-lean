module

public import PCF.Continuation.ScalarGlobal

/-! # Recover the additive constant of a solution from its original data

At a smooth time the state read from the normalized coordinate represents
exactly the original scalar minus its Aubin–Mabuchi energy.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {ι : E →L[ℝ] F} {c : CoverChart H a ι}

theorem CoverChart.GlobalSolution.slice {z : E} {u : ℝ → E} (sol : c.GlobalSolution ν z u)
    {t : ℝ} (ht : 0 < t) : a.SmoothScalar (fun x => c.ev x (ι (u t))) := by
  intro i
  exact (sol.2.2.2 i).comp (f := fun y => (t,y))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)

namespace CoverModel.SliceGeometry
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {log : E → F}
  {m : CoverModel H a ν (P.evolution ι log)}
  [CompleteSpace E] [CompleteSpace F] (s : m.SliceGeometry)

include s in
theorem normalized_value {z : E} (hz : z ∈ P.U)
    (hs : a.SmoothScalar (fun x => m.ev x (ι z))) (x : X) :
    m.family.φ (m.state (m.normalize z)) x = m.ev x (ι z) - m.energy z := by
  have eq : ⇑(m.read (ι (m.normalize z))) = fun y => m.ev y (ι z) - m.energy z :=
    s.read_sub z _
  have sm : a.SmoothScalar (fun y => m.ev y (ι (m.normalize z))) := by
    change a.SmoothScalar (m.read (ι (m.normalize z)))
    rw [eq]
    exact fun i => (hs i).sub contDiffOn_const
  have mem := s.normalize_mem hz
  have reg := m.regular_of_smooth s.unit ((m.pos _).mp mem) sm
  rw [← m.potential, s.recover mem reg (s.energy_normalize hz)]
  exact congrFun eq x

end CoverModel.SliceGeometry

namespace CoverChart.ContinuationData
variable [CompleteSpace E] [CompleteSpace F] (d : c.ContinuationData ν)

omit [CompleteSpace F] in
theorem energy_of_represents {z : E} (hz : z ∈ c.domain) {u : a.Potential}
    (p : c.family.b.Represents u (fun x => c.ev x (ι z))) :
    d.cover.energy z = c.family.b.aubinMabuchi ν u (fun x => c.ev x (ι z)) :=
  d.cover.extension.choose_spec.2.1 z hz u p

theorem normalized_value {z : E} {u : ℝ → E} (sol : c.GlobalSolution ν z u)
    {t : ℝ} (ht : 0 < t) (x : X) :
    c.family.φ (d.cover.state (d.cover.normalize (u t))) x =
      c.ev x (ι (u t)) - d.cover.energy (u t) :=
  d.analysis.geometry.normalized_value (sol.2.1.2.1 (le_of_lt ht)) (sol.slice ht) x

end CoverChart.ContinuationData
end PCF.Flow
