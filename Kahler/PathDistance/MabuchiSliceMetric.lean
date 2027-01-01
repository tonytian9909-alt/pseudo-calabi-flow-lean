module

public import Kahler.PathDistance.LocalMabuchiMetric
public import Kahler.PathDistance.OrbitMinimum

/-! # Mabuchi pseudometric and uniform control on the energy slice

Only normalized potentials must be joined by paths. An affine competitor
gives the half-oscillation bound, hence control by a uniform bound
on the difference of the two potentials.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

/-- A distance realized by chains on a subset satisfies the pseudometric
laws there. Pairs outside the subset need not be linked. -/
theorem Chain.pseudoMetricOn_of_eq {X : Type*} {w : X → X → ℝ → Prop}
    {d : X → X → ℝ} {S : Set X}
    (eq : ∀ {x y}, x ∈ S → y ∈ S → d x y = distance w x y)
    (link : ∀ {x y}, x ∈ S → y ∈ S → ∃ r, Chain w x y r) :
    PseudoMetricOn d S where
  diag hx := (eq hx hx).trans (diag w _)
  symm hx hy := (eq hx hy).trans ((symm w _ _).trans (eq hy hx).symm)
  triangle hx hy hz := by
    rw [eq hx hz,eq hx hy,eq hy hz]
    refine sub_le_iff_le_add.mp (le_csInf (link hx hy) fun _ p => sub_le_iff_le_add.mpr ?_)
    refine sub_le_iff_le_add'.mp (le_csInf (link hy hz) fun _ q => sub_le_iff_le_add'.mpr ?_)
    exact (p.append q).distance_le

namespace ComplexCover.Form.LocallyKahler
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "μ" => (MeasureTheory.volume : Measure (ι → ℂ))
include h

theorem distanceL2_pseudoMetricOn : PseudoMetricOn G.distanceL2 G.energySlice := by
  refine Chain.pseudoMetricOn_of_eq (w := h.potential.mabuchiEdge μ)
    (fun hf hg => h.distanceL2_eq_mabuchiDistance μ hf hg) ?_
  intro f g hf hg
  rw [← h.energySlice_eq] at hf hg
  obtain ⟨p,edge,_⟩ := h.potential.mabuchi_affine μ hf hg
  exact ⟨p.mabuchiLength,edge⟩

theorem distanceL2_le_half_of_bounds (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    {l u : ℝ} (bound : ∀ x, g x - f x ∈ Icc l u) :
    G.distanceL2 f g ≤ (u - l) / 2 := by
  rw [h.distanceL2_eq_mabuchiDistance μ hf hg]
  rw [← h.energySlice_eq] at hf hg
  exact h.potential.mabuchiDistance_le μ hf hg bound

theorem distanceL2_le (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    {ε : ℝ} (bound : ∀ x, |g x - f x| ≤ ε) : G.distanceL2 f g ≤ ε := by
  simpa only [sub_neg_eq_add,add_self_div_two] using
    h.distanceL2_le_half_of_bounds hf hg (fun x => abs_le.mp (bound x))

end ComplexCover.Form.LocallyKahler
end Kahler
