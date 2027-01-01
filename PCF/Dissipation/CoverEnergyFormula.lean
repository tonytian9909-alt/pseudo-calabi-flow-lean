module

public import PCF.Dissipation.CoverEnergyVariation
public import Kahler.Energy.CoverAubinVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mabuchi's functional on the E = 0 slice

The static identification is stated on pairs of potentials. At the origin
the K-energy is zero. For the Ricci twist the same fixed background Ricci
form is used in every difference. No derivative of the K-energy is assumed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler Set MeasureTheory

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]

/-- The second identity is the cocycle formula for the Ricci twist.
It is needed because the model's set of normalized potentials need
not contain the straight segments joining them. -/
structure MabuchiFormula (d : m.InCharts a) (ν : Measure (Fin m.n → ℂ))
    [haar : ν.IsAddHaarMeasure] : Prop where
  origin : ∀ h, m.entropy h - m.mabuchi h =
    d.b.ricciPrimitive ν d.b (d.u h) (m.potential h)
  difference : ∀ h k, (m.entropy k - m.mabuchi k) - (m.entropy h - m.mabuchi h) =
    d.b.ricciPrimitive ν (d.u h) (d.u k) (m.potential k - m.potential h)

variable (mean : d.Mean ν) (alpha : AlphaInvariant m.mean d.b.admissible)

/-- The only geometric constants are the background Ricci bound L and
the bound C on sup φ − mean φ obtained from the alpha invariant. -/
def entropyComparisonConstant :=
  1 + d.b.uniform_traceRicci.choose * m.n * (2 * d.momentConstant ν mean alpha + m.n + 2)

theorem entropyComparisonConstant_pos : 0 < d.entropyComparisonConstant ν mean alpha := by
  have hc := d.momentConstant_pos ν mean alpha
  have hl := d.b.uniform_traceRicci.choose_spec.1
  unfold entropyComparisonConstant
  positivity

theorem chen_bound (normal : d.Normalized ν) (formula : d.MabuchiFormula ν) (h : H) :
    |m.mabuchi h - m.entropy h| ≤ d.entropyComparisonConstant ν mean alpha * (1 + m.mean (m.potential h)) := by
  let L := d.b.uniform_traceRicci.choose
  let J := m.mean (m.potential h)
  let C := d.momentConstant ν mean alpha
  have hj : 0 ≤ J := d.jNonneg ν mean normal h
  have hc : 0 < C := d.momentConstant_pos ν mean alpha
  have hl : 0 ≤ L := d.b.uniform_traceRicci.choose_spec.1
  have hgap : m.gap h ≤ m.n * J := (d.aubin ν mean normal h).2.1
  rw [abs_sub_comm, formula.origin]
  have bound := (d.represents h).ricciPrimitive_bound a.cutoffs ν hl
    d.b.uniform_traceRicci.choose_spec.2 (add_nonneg hj hc.le)
      (d.supPotential_le ν mean alpha h)
  rw [Fintype.card_fin, sub_eq_add_neg, ← d.gap_eq ν mean] at bound
  refine bound.trans ?_
  change L * m.n * (2 * (J + C) + m.gap h) ≤
    (1 + L * m.n * (2 * C + m.n + 2)) * (1 + J)
  rw [add_mul, mul_assoc (L * _)]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hgap, Nat.cast_nonneg m.n (α := ℝ), mul_nonneg hc.le hj]

/-- Compute the derivative of the Ricci term using its static differences.
The argument uses the chartwise space-time regularity only on the interior. -/
theorem twist_variation (endpoints : d.ThroughBoundary) (formula : d.MabuchiFormula ν) :
    Variation m (fun h => m.entropy h - m.mabuchi h)
      (fun h => ∫ x, m.flowSpeed h x * m.ric h x ∂(d.u h).probability ν) := by
  intro φ I sol s t sub
  let u (r : ℝ) := m.potential (φ r)
  let E (r : ℝ) := m.entropy (φ r) - m.mabuchi (φ r)
  have rep (r) : d.b.Represents (d.u (φ r)) (u r) := d.represents _
  have diff (r j) : E j - E r = d.b.ricciPrimitive ν (d.u (φ r)) (d.u (φ j)) (u j - u r) :=
    formula.difference _ _
  refine ⟨(ComplexCover.Potential.ricciPrimitive_continuous a.cutoffs ν rep diff
    (endpoints.potential φ I sol.1)).mono sub, fun r hr => ?_⟩
  have inside : Ioo s t ⊆ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo
  have reg := a.time_regular (φ := u) (I := I) (d.jointPotential_one sol.1)
  have hd (j) (hj : j ∈ interior I) (x : M) :
      HasDerivAt (fun z => u z x) (m.flowSpeed (φ j) x) j :=
    (sol.2 j (interior_subset hj) x).hasDerivAt (mem_interior_iff_mem_nhds.mp hj)
  have cv : ContinuousOn (Function.uncurry fun j => m.flowSpeed (φ j)) (interior I ×ˢ univ) :=
    reg.2.1.congr (fun p hp => (hd p.1 hp.1 p.2).deriv.symm)
  simp_rw [d.ricci]
  exact ComplexCover.Potential.ricciPrimitive_deriv a.cutoffs ν rep diff isOpen_interior
    (inside hr) (d.joint φ I sol.1) cv hd

end PCF.Flow.Model.InCharts
