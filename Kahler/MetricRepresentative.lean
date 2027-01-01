module

public import Kahler.RechartDescent
public import Kahler.CoverVolume

/-! # Changing local primitives of a background metric

The background primitives may differ by unrelated pluriharmonic
functions on different charts. Admissibility, the perturbed metric
and the associated volume only depend on the background matrix
on each chart source.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b k v u : a.Potential} {φ : M → ℝ}

theorem admissible_iff_of_metric
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    b.admissible φ ↔ k.admissible φ := by
  rw [b.admissible_iff,k.admissible_iff]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun y =>
    forall_congr' fun hy => by rw [eq i y hy]

namespace Represents

theorem metric_eq_of_metric (h : b.Represents v φ) (g : k.Represents u φ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    v.metric i y = u.metric i y := by
  have d := (h.gram hy).symm.trans (g.gram hy)
  rw [eq i y hy] at d
  exact sub_left_inj.mp d

theorem rebase_metric (h : b.Represents v φ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    ∃ u, k.Represents u φ ∧ ∀ i y, y ∈ (a.e i).source → u.metric i y = v.metric i y := by
  obtain ⟨u,g⟩ := (admissible_iff_of_metric (φ := φ) eq).mp ⟨v,h⟩
  exact ⟨u,g,fun i y hy => (h.metric_eq_of_metric g eq i y hy).symm⟩

end Represents

theorem ratio_eq_of_metric (p : a.Potential)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    p.ratio b = p.ratio k := by
  funext x
  have hy := a.point_mem x
  rw [← a.point_eq x, p.ratio_log b hy, p.ratio_log k hy, eq _ _ hy]

variable [Countable κ] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem volume_eq_of_metric
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    b.volume ν = k.volume ν := by
  rw [k.volume_ratio ν b, ratio_eq_of_metric k eq]
  exact (k.volume_ratio ν k).symm

namespace Represents

theorem volume_eq_of_metric (h : b.Represents v φ) (g : k.Represents u φ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    v.volume ν = u.volume ν :=
  Potential.volume_eq_of_metric ν (h.metric_eq_of_metric g eq)

theorem rebase_volume (h : b.Represents v φ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    ∃ u, k.Represents u φ ∧ u.volume ν = v.volume ν := by
  obtain ⟨u,g,m⟩ := h.rebase_metric eq
  exact ⟨u,g,Potential.volume_eq_of_metric ν m⟩

end Represents
end Kahler.ComplexCover.Potential
