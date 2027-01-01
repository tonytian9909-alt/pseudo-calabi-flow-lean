module

public import PCF.Stability.Projection.ManifoldOrbit
public import PCF.Stability.Projection.OrbitGroupBound
public import Kahler.PathDistance.MabuchiVolumeUnit

/-! # Chen–Zheng Lemmas 7.4 and 7.5 on the original manifold

The spatial norms use the fixed ball refinement of the local primitive
atlas. Choose one radius before the exponent, the potential and its
lift. Changing the volume convention only rescales the distance.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Kahler.Spatial
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

local notation "G" => g.toForm

local notation "A" => ComplexCover.of_manifold (Fin n) X

/-- Lemma 7.4 and Remark 7.1 for every fixed order. A single bound holds
for all Hölder exponents in [0,1]. Use Chen–Zheng's i/2 coefficient
and the full top power at fixed coefficient matrix and potential. -/
theorem manifold_orbit_holder (K : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound →
    ∀ (D : ℝ) (k : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ (G).orbitSlice 0, (G).halfScaledDistance 0 ρ ≤ D →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1)
        (C * (G).halfScaledDistance 0 ρ) k (h.atlas.ballRefinement.localScalar ρ i) := by
  intro h b
  let := b.chartMetric
  intro ref distance D k
  have pos : 0 < Real.sqrt ((1/2 : ℝ)^n * (G).topMass) := by
    rw [h.topMass_eq]
    exact Real.sqrt_pos.mpr (mul_pos (pow_pos (half_pos zero_lt_one) n) h.potential.topMass_pos)
  have bounds := orbit_bounds_of_form h hn (K.constantScalar_iff.mp crit) ref
    b.chartMetric_background distance (D / Real.sqrt ((1/2 : ℝ)^n * (G).topMass))
  obtain ⟨C,hc,est⟩ := bounds.holder h k
  refine ⟨_,div_pos hc pos,fun ρ mem rad α ha upper i => ?_⟩
  rw [h.halfScaledDistance_eq_distanceL2,Fintype.card_fin] at rad ⊢
  rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
  exact est ρ mem ((le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le rad)) α ha upper i

/-- Lemma 7.5 for the nearest potential chosen in (7.6). The derivative
constant, and the bound on the group element, depend on the prescribed
radius R. They are fixed before ε, φ, ρ, σ and α. -/
theorem manifold_projection_estimates (K : g.IsKahler) (hn : 0 < n)
    (crit : g.fullForm.ConstantScalar) (d : (A).Aut₀ → (A).Aut₀ → ℝ)
    (cont : ContinuousAt (d 1) 1) (tri : ∀ f g h, d f h ≤ d f g + d g h)
    (left : ∀ f g h, d (f * g) (f * h) = d g h) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → (G).unitWedge.DarvasPathBound → (G).BermanUniqueness →
    ∀ R : ℝ, ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ ε ≤ R, ∀ φ ∈ (G).energySlice,
      (∀ x, |φ x| ≤ ε) → ∃ ρ ∈ (G).orbitSlice 0, ∃ σ : (A).Aut₀,
        (G).pullsPerturbation ρ 0 σ.val.val.toContinuousMap ∧ d 1 σ ≤ L ∧
        (∀ x ∈ (G).orbitSlice 0, (G).halfScaledDistance φ ρ ≤ (G).halfScaledDistance φ x) ∧
        (G).halfScaledDistance 0 ρ ≤ Real.sqrt ((1/2 : ℝ)^n * (G).topMass) * (2 * ε) ∧
        ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1) (C * ε) 3
          (h.atlas.ballRefinement.localScalar ρ i) := by
  intro h b
  let := b.chartMetric
  intro ref distance rigid R
  have bounds := orbit_bounds_of_form h hn (K.constantScalar_iff.mp crit) ref
    b.chartMetric_background distance (2*R)
  obtain ⟨C,hc,size⟩ := bounds.holder h 3
  obtain ⟨L,hl,group⟩ := bounds.group_bound h hn b.chartMetric_background d cont tri left
  refine ⟨C*2,L,mul_pos hc zero_lt_two,hl,fun ε small φ hφ cap => ?_⟩
  obtain ⟨ρ,mem,near,_,rad,_⟩ := manifold_orbit_projection K hn crit ref distance rigid φ hφ ε cap
  have bound := rad.trans (mul_le_mul_of_nonneg_left small zero_le_two)
  obtain ⟨σ,hσ,pull⟩ := mem.2
  rw [← (A).aut₀_biholomorphic] at hσ
  obtain ⟨s,rfl⟩ := hσ
  refine ⟨ρ,mem,s,pull,group ρ mem bound s pull,?_,?_,fun α ha upper i => ?_⟩
  · intro x hx
    rw [h.halfScaledDistance_eq_distanceL2,h.halfScaledDistance_eq_distanceL2]
    exact mul_le_mul_of_nonneg_left (near x hx) (Real.sqrt_nonneg _)
  · rw [h.halfScaledDistance_eq_distanceL2,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left rad (Real.sqrt_nonneg _)
  rw [mul_assoc]
  exact (size ρ mem bound α ha upper i).mono Set.Subset.rfl (mul_le_mul_of_nonneg_left rad hc.le)

end PCF.Flow
