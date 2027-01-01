module

public import Kahler.EnergyComparisonLimits
public import Kahler.Pluripotential.EnvelopeMaximal
public import Kahler.Pluripotential.RelativeCapacity
public import Kahler.CapacityIncrement

/-! # From local comparisons to a capacity increment

The projected ball is X. Its compact subsets are the closure of E
and F, while the relative capacity uses tests on the open E itself.
The two maximality arguments use different first barriers.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {A : Set X → (X → ℝ) → Prop} {MA : (X → ℝ) → Measure X} {N : ℕ}
  {E F Z : Set X} {P h k : X → ℝ} {b t : ℝ}

/-- Apply local comparison twice, then use the zero-measure implication
of Bedford–Taylor only on open sets where maximality has been proved. -/
theorem envelope_off
    (env : IsGreatest {f | A univ f ∧ f ≤ b • h ∧ f ≤ (b+t) • k} P)
    (paste : Pasting A P) (sub : F ⊆ E) (hb : 0 ≤ b) (lo : ∀ x, -1 ≤ h x)
    (a : MaximalOn A (closure E)ᶜ (b • h)) (d : MaximalOn A Fᶜ ((b+t) • k))
    (maximum : MaximalOn A univ (fun _ => -b))
    (gap : IsOpen ({x | P x < -b} \ F))
    (vanish : ∀ O, IsOpen O → MaximalOn A O P → MA P O = 0)
    (exceptional : MA P Z = 0) (level : ∀ x ∈ closure E \ Z, h x = -1) :
    MA P ({x | P x < (b • h) x} \ F) = 0 := by
  have outer := envelope_maximal env paste a d (Subset.refl _)
    (compl_subset_compl.mpr (sub.trans subset_closure)) (fun x _ => env.1.2.1 x) le_rfl
  have low : (fun _ => -b) ≤ b • h := by
    intro x
    simpa only [Pi.smul_apply, smul_eq_mul, mul_neg_one] using
      mul_le_mul_of_nonneg_left (lo x) hb
  have inner := envelope_maximal (O := {x | P x < -b} \ F) env paste maximum d
    (subset_univ _) (fun _ hx => hx.2) (fun _ hx => hx.1.le) low
  exact obstacle_outside (vanish _ isClosed_closure.isOpen_compl outer)
    (vanish _ gap inner) exceptional level

/-- Construct the increment hypotheses without assuming either mass
estimate of Claim 5.18. The affine laws concern two different domains. -/
theorem Obstacle.of_relative {psh : (E → ℝ) → Prop} {localMA : (E → ℝ) → Measure E}
    (env : IsGreatest {f | A univ f ∧ f ≤ b • h ∧ f ≤ (b+t) • k} P)
    (paste : Pasting A P) (sub : F ⊆ E) (hb : 0 < b) (ht : 0 < t)
    (lo : ∀ x, -1 ≤ h x) (hi : ∀ x, h x ≤ 0) (ord : h ≤ k)
    (admissible : A univ ((b+t) • h))
    (a : MaximalOn A (closure E)ᶜ (b • h)) (d : MaximalOn A Fᶜ ((b+t) • k))
    (maximum : MaximalOn A univ (fun _ => -b))
    (gap : IsOpen ({x | P x < -b} \ F))
    (vanish : ∀ O, IsOpen O → MaximalOn A O P → MA P O = 0)
    (ambient : AffineScaling (A univ) MA N)
    (reg : A univ (fun x => (P x + (b+t)) / (2*(b+t))))
    (null : relativeCapacity (A univ) MA Z = 0)
    (level : ∀ x ∈ closure E \ Z, h x = -1)
    (meas : MeasurableSet E) (mf : MeasurableSet F) (inside : ∀ x ∈ E, h x = -1)
    (test : psh (obstacleTest E P b t)) (scale : AffineScaling psh localMA N)
    (locality : localMA (E.domRestrict P) = (MA P).comap (Subtype.val : E → X))
    (finite : relativeCapacity psh localMA (Subtype.val ⁻¹' F) ≠ ⊤)
    (first : Comparison MA N P ((b+t) • k)) (second : Comparison MA N P (b • h)) :
    Obstacle MA N h k P F b t (relativeCapacity psh localMA (Subtype.val ⁻¹' F)).toReal := by
  have pos := add_pos hb ht
  have lower : (b+t) • h ≤ P := by
    refine env.2 ⟨admissible, fun x => ?_, fun x => mul_le_mul_of_nonneg_left (ord x) pos.le⟩
    exact mul_le_mul_of_nonpos_right (le_add_of_nonneg_right ht.le) (hi x)
  have upper := env.1.2.1
  have bound (x : X) : |P x| ≤ b+t := by
    have l := lower x
    have r := upper x
    simp only [Pi.smul_apply, smul_eq_mul] at l r
    apply abs_le.mpr
    constructor
    · exact le_trans (by simpa using mul_le_mul_of_nonneg_left (lo x) pos.le) l
    · exact r.trans ((mul_nonpos_of_nonneg_of_nonpos hb.le (hi x)).trans pos.le)
  have ex := ambient.mass_zero pos bound reg null
  have off := envelope_off env paste sub hb.le lo a d maximum gap vanish ex level
  obtain ⟨fin, mass⟩ := obstacle_mass meas sub ht inside lower upper test scale locality finite
  exact ⟨lower, upper, mf, fin, (second.mixed.sub second.left).aestronglyMeasurable,
    off, mass, first.lower, second.upper⟩

end Kahler.InverseCapacity
