module

public import PCF.Continuation.Criterion
public import Kahler.CoverPartition

/-! # Applying the weighted gradient estimates to an entropy-normalized flow

Identify the fields of the flow with those of one complex cover.
The derivative within the solution interval gives the ordinary
derivative at each interior time, with offset minus the entropy.
This construction supplies the weighted gradient field of CriterionInputs.
It does not use or provide the higher regularity or restart inputs.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model
open Kahler MeasureTheory Set ContinuationEstimates

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M}

/-- Identifications and regularity needed to read the model in charts.
The Laplacian identification need only apply to the pressure equation. -/
structure InCharts (m : Model H M) (a : ComplexCover (Fin m.n) κ M) where
  b : a.Potential
  u : H → a.Potential
  represents : ∀ h, b.Represents (u h) (m.potential h)
  density : ∀ h, b.ratio (u h) = m.F h
  ricci : ∀ h x, m.ric h x = (b.frame (u h) x).traceRicci
  density_c3 : ∀ h i, ContDiffOn ℝ 3 (m.F h ∘ a.e i) (a.e i).source
  pressure : ∀ h i, ContDiffOn ℝ 2 (m.P h ∘ a.e i) (a.e i).source
  poisson : ∀ h g, m.solves h (m.P h) g → (u h).laplacian (m.P h) = g
  joint : ∀ φ I, m.smooth φ I → ∀ i,
    ContDiffOn ℝ 4 (fun z : ℝ × (Fin m.n → ℂ) => (u (φ z.1)).v i z.2)
      (interior I ×ˢ (a.e i).source)

namespace InCharts
variable (d : m.InCharts a)

def family : CoverFamily a H := ⟨d.b, d.u, m.potential, d.represents⟩

include d in
theorem pressure_one (h : H) (i : κ) :
    ContDiffOn ℝ 1 (m.P h ∘ a.e i) (a.e i).source :=
  (d.pressure h i).of_le (by norm_num)

theorem solves {φ : ℝ → H} {I : Set ℝ} (h : m.Solution φ I) :
    d.family.solves d.pressure_one m.Rbar φ I := by
  let p := d.family.path d.pressure_one φ
  have joint : p.Joint (interior I) := d.joint φ I h.1
  refine ⟨joint, ?_⟩
  intro t ht
  have flow (x : M) : HasDerivAt (fun r => p.φ r x)
      (p.F t x + p.P t x + -m.entropy (φ t)) t := by
    change HasDerivAt (fun r => m.potential (φ r) x)
      (d.b.ratio (d.u (φ t)) x + m.P (φ t) x + -m.entropy (φ t)) t
    rw [d.density, ← sub_eq_add_neg]
    exact (h.2 t (interior_subset ht) x).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have pressure (i : κ) : ContDiffOn ℝ 3 (p.P t ∘ a.e i) (a.e i).source := by
    apply p.regular_pressure isOpen_interior joint ht flow i
    change ContDiffOn ℝ 3 (d.b.ratio (d.u (φ t)) ∘ a.e i) (a.e i).source
    rw [d.density]
    exact d.density_c3 (φ t) i
  refine ⟨⟨-m.entropy (φ t), flow, pressure, ?_⟩⟩
  intro x
  have e := congrFun (d.poisson (φ t) _ (m.equation (φ t))) x
  rw [d.ricci, d.b.frame_traceRicci_swap] at e
  exact e

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] [Fintype κ]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]

/-- Recover the weighted and comparison estimates for the actual
solution predicate. The chart cutoffs are chosen on the given cover. -/
theorem gradientEstimates (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν)) {q α : ℝ}
    (hq : 2 * (m.n : ℝ) < q) (ha : 0 < α) (hl : α < 1) (potential : ℝ → H → ℝ) :
    GradientEstimates m.criterionEquation (d.family.norms ν hq ha hl potential) := by
  have h := d.family.gradientEstimates d.pressure_one a.cutoffs ν hp hs hq ha hl potential m.Rbar
  have eq : d.family.F = m.F := funext d.density
  constructor
  · intro B hB
    obtain ⟨δ, hd, tests⟩ := h.weighted B hB
    refine ⟨δ, hd, ?_⟩
    intro ω hw L hL
    obtain ⟨γ, K, hγ, bound⟩ := tests ω hw L hL
    refine ⟨γ, K, hγ, ?_⟩
    intro φ I sol s sub hf
    exact bound φ I (d.solves sol) s sub (by
      change ∀ t ∈ Ico s (s+L), ∀ x, |d.family.F (φ t) x| ≤ B
      rw [eq]
      exact hf)
  · intro B D
    obtain ⟨C, bound⟩ := h.comparison B D
    refine ⟨C, fun u hf => bound u ?_⟩
    change ∀ x, |d.family.F u x| ≤ B
    rw [eq]
    exact hf

end InCharts
end PCF.Flow.Model
