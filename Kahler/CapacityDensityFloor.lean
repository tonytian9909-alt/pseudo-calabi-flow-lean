module

public import Kahler.LocalMASmooth
import Kahler.Pluripotential.PSHSubmean

/-! # Lower bounds on relative capacity from a smooth local density

Compute the mass of one admissible test in exterior-power units.
Only the density needs to be measurable. The subset on which its
lower bound is known and the capacity set may be arbitrary.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory LocalMixed ComplexCoordinates ComplexHessian
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {m : ℕ} {Ω S : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℝ}
  {μ : Measure Ω} {MA : (Ω → ℝ) → Measure Ω} {F : Set Ω} {a : ℝ}

/-- A pointwise density floor on S gives a mass bound on its copy
in the domain, without an ambient extension of the local measure. -/
theorem IsLocalMA.density_floor (ma : IsLocalMA (Ω.domRestrict f) μ)
    (op : IsOpen Ω) (sm : ContDiff ℝ ∞ f) (p : ContinuousPSHOn Ω f)
    (sub : S ⊆ Ω) (floor : ∀ x ∈ S, a ≤ topWedgeDensity (form f x)) :
    ENNReal.ofReal a * volume S ≤ μ (Subtype.val ⁻¹' S) := by
  let ρ := volume.comap (Subtype.val : Ω → (Fin m → ℂ))
  let d (x : Ω) := topWedgeDensity (form f x.val)
  have meas : Measurable (fun x => ENNReal.ofReal (d x)) := by
    have cf : Continuous (form f) := continuous_iff_continuousAt.mpr fun _ =>
      (contDiff_gram X Y (contDiff_ofReal sm.contDiffAt) (m := 0) (by simp)).continuousAt
    have ps (x : Ω) : (form f x.val).PosSemidef :=
      (continuousPSHOn_iff_gram op (sm.of_le (by simp)).contDiffOn).mp p x x.property
    simp_rw [d, topWedgeDensity_eq (ps _)]
    exact (continuous_const.mul
      (Complex.continuous_re.comp (cf.matrix_det.comp continuous_subtypeVal))).measurable.ennreal_ofReal
  have copy : ρ (Subtype.val ⁻¹' S) = volume S := by
    unfold ρ
    rw [(MeasurableEmbedding.subtypeVal op.measurableSet).comap_apply,
      Subtype.image_preimage_val, inter_eq_self_of_subset_right sub]
  rw [ma.smooth_density op sm p, ← copy, ← setLIntegral_const]
  exact (setLIntegral_mono meas (fun x hx => ENNReal.ofReal_le_ofReal (floor x hx))).trans
    (withDensity_apply_le _ _)

/-- The smooth function need only be normalized on Ω, and its
density need only be bounded below on the smaller set S. -/
theorem LocalOperator.density_floor (ma : LocalOperator Ω MA)
    (op : IsOpen Ω) (sm : ContDiff ℝ ∞ f) (p : ContinuousPSHOn Ω f)
    (bd : ∀ x ∈ Ω, f x ∈ Icc (0 : ℝ) 1)
    (sub : S ⊆ Ω) (inc : Subtype.val ⁻¹' S ⊆ F)
    (floor : ∀ x ∈ S, a ≤ topWedgeDensity (form f x)) :
    ENNReal.ofReal a * volume S ≤ relativeCapacity (psh Ω) MA F := by
  have test : CapacityTest (psh Ω) (Ω.domRestrict f) :=
    ⟨psh_domRestrict_iff.mpr ⟨p.cont.upperSemicontinuousOn,p.circleSubmean⟩,
      fun x => bd x x.property⟩
  exact ((ma.test _ test).density_floor op sm p sub floor).trans
    ((measure_mono inc).trans (test.mass_le MA F))

end Kahler.InverseCapacity
