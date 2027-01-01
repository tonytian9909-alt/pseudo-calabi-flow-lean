module

public import Kahler.ExtremalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative Bedford–Taylor capacity and the two masses in Claim 5.18

Tian–Zheng, arXiv:2612.44063v1, §5.4.1, (5.27), (5.33) and p. 60.
Use the domain itself as the type of a test. In Step 5 the ambient
domain is the ball X, the test domain is the open set E, and the
compact set F is the closure of the next domain. The identification
of the two measure operators is needed only for P restricted to E.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {F : Set X}
  {PSH : (X → ℝ) → Prop} {MA : (X → ℝ) → Measure X} {v P : X → ℝ}

def CapacityTest (PSH : (X → ℝ) → Prop) (v : X → ℝ) : Prop :=
  PSH v ∧ ∀ x, v x ∈ Icc (0 : ℝ) 1

/-- Equation (5.27). Take the supremum before converting masses to real
numbers, so that a test of infinite mass gives infinite capacity. -/
def relativeCapacity (PSH : (X → ℝ) → Prop) (MA : (X → ℝ) → Measure X)
    (F : Set X) : ℝ≥0∞ :=
  sSup {m | ∃ v, CapacityTest PSH v ∧ MA v F = m}

theorem CapacityTest.mass_le (hv : CapacityTest PSH v) (MA : (X → ℝ) → Measure X)
    (F : Set X) : MA v F ≤ relativeCapacity PSH MA F :=
  le_sSup (show MA v F ∈ {m | ∃ w, CapacityTest PSH w ∧ MA w F = m} from ⟨v,hv,rfl⟩)

theorem relativeCapacity_le_iff {C : ℝ≥0∞} :
    relativeCapacity PSH MA F ≤ C ↔ ∀ v, CapacityTest PSH v → MA v F ≤ C := by
  refine ⟨fun h _ hv => (hv.mass_le MA F).trans h,fun h => sSup_le ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact h v hv

/-- The required boundedness is uniform over all tests on the domain. -/
theorem relativeCapacity_ne_top_iff :
    relativeCapacity PSH MA F ≠ ⊤ ↔
      ∃ C : ℝ, ∀ v, CapacityTest PSH v → MA v F ≤ ENNReal.ofReal C := by
  constructor
  · intro fin
    refine ⟨(relativeCapacity PSH MA F).toReal,relativeCapacity_le_iff.mp ?_⟩
    rw [ENNReal.ofReal_toReal fin]
  · rintro ⟨C,bound⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relativeCapacity_le_iff.mpr bound)

/-- Positive affine changes of a bounded test multiply its measure
by the Nth power of the slope. The translation is arbitrary. -/
def AffineScaling (PSH : (X → ℝ) → Prop) (MA : (X → ℝ) → Measure X) (N : ℕ) : Prop :=
  ∀ v, CapacityTest PSH v → ∀ s d : ℝ, 0 < s →
    MA (fun x => s * v x + d) = ENNReal.ofReal (s ^ N) • MA v

theorem AffineScaling.mass_le (scale : AffineScaling PSH MA N) (hv : CapacityTest PSH v)
    {s d : ℝ} (hs : 0 < s) (recover : ∀ x, s * v x + d = P x) (F : Set X) :
    MA P F ≤ ENNReal.ofReal (s ^ N) * relativeCapacity PSH MA F := by
  have eq := scale v hv s d hs
  rw [funext recover] at eq
  rw [eq, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (hv.mass_le MA F) _

/-- The last implication in (5.33) for bounded potentials. It uses the
same scaling law as the mass bound for the moving obstacle. -/
theorem AffineScaling.mass_zero (scale : AffineScaling PSH MA N)
    {C : ℝ} (pos : 0 < C) (bound : ∀ x, |P x| ≤ C)
    (psh : PSH (fun x => (P x + C) / (2*C))) (zero : relativeCapacity PSH MA F = 0) :
    MA P F = 0 := by
  have hs : 0 < 2 * C := mul_pos zero_lt_two pos
  have hv : CapacityTest PSH (fun x => (P x + C) / (2*C)) := by
    refine ⟨psh,fun x => ?_⟩
    obtain ⟨lo,hi⟩ := abs_le.mp (bound x)
    exact ⟨div_nonneg (by linarith only [lo]) hs.le,
      (div_le_one hs).mpr (by linarith only [hi])⟩
  have h := scale.mass_le (P := P) (d := -C) hv hs
    (fun x => by rw [mul_div_cancel₀ _ hs.ne']; ring) F
  rw [zero, mul_zero] at h
  exact bot_unique h

variable {E Z : Set X} {h : X → ℝ} {b t : ℝ}

/-- The test is defined only on E. No value on its boundary is used. -/
def obstacleTest (E : Set X) (P : X → ℝ) (b t : ℝ) (x : E) : ℝ :=
  1 + (P x + b) / t

omit [MeasurableSpace X] in
theorem obstacle_test_on {Y : Type*} {psh : (Y → ℝ) → Prop} (ι : Y → X)
    (ht : 0 < t) (level : ∀ x, h (ι x) = -1)
    (lower : (b+t) • h ≤ P) (upper : P ≤ b • h)
    (reg : psh (fun x => 1 + (P (ι x) + b) / t)) :
    CapacityTest psh (fun x => 1 + (P (ι x) + b) / t) := by
  refine ⟨reg,fun x => ?_⟩
  have lo := lower (ι x)
  have hi := upper (ι x)
  simp only [Pi.smul_apply, smul_eq_mul, level x, mul_neg_one] at lo hi
  have l : -1 ≤ (P (ι x) + b) / t := (le_div_iff₀ ht).mpr (by linarith only [lo])
  have r : (P (ι x) + b) / t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hi]) ht.le
  exact ⟨by linarith only [l],by linarith only [r]⟩

omit [MeasurableSpace X] in
theorem obstacle_test {psh : (E → ℝ) → Prop}
    (ht : 0 < t) (level : ∀ x ∈ E, h x = -1)
    (lower : (b+t) • h ≤ P) (upper : P ≤ b • h)
    (reg : psh (obstacleTest E P b t)) :
    CapacityTest psh (obstacleTest E P b t) :=
  obstacle_test_on Subtype.val ht (fun x : E => level x x.property) lower upper reg

/-- The local domain may be given in its own coordinates. Only equality
of the two measures on the indicated sets is needed. -/
theorem obstacle_mass_on {Y : Type*} [MeasurableSpace Y]
    {psh : (Y → ℝ) → Prop} {M : (Y → ℝ) → Measure Y} {G : Set Y}
    (ι : Y → X) (ht : 0 < t) (level : ∀ x, h (ι x) = -1)
    (lower : (b+t) • h ≤ P) (upper : P ≤ b • h)
    (reg : psh (fun x => 1 + (P (ι x) + b) / t)) (scale : AffineScaling psh M N)
    (locality : M (P ∘ ι) G = MA P F)
    (fin : relativeCapacity psh M G ≠ ⊤) :
    MA P F ≠ ⊤ ∧ (MA P).real F ≤ t ^ N * (relativeCapacity psh M G).toReal := by
  have test := obstacle_test_on ι ht level lower upper reg
  have recover (x : Y) : t * (1 + (P (ι x) + b) / t) + (-(b+t)) = (P ∘ ι) x := by
    rw [mul_add, mul_div_cancel₀ _ ht.ne', Function.comp_apply]
    ring
  have bound := scale.mass_le test ht recover G
  rw [locality] at bound
  have finite := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t ^ N)) fin
  refine ⟨ne_top_of_le_ne_top finite bound,?_⟩
  have real := ENNReal.toReal_mono finite bound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)] at real

/-- Claim 5.18, first estimate, before the choice of height. Here
`c = (relativeCapacity psh localMA (Subtype.val ⁻¹' F)).toReal`. The
supremum is over local tests, not just restrictions of ambient tests.
The argument needs only measurability of E and the inclusion F ⊆ E. -/
theorem obstacle_mass {psh : (E → ℝ) → Prop} {localMA : (E → ℝ) → Measure E}
    (meas : MeasurableSet E) (sub : F ⊆ E) (ht : 0 < t) (level : ∀ x ∈ E, h x = -1)
    (lower : (b+t) • h ≤ P) (upper : P ≤ b • h)
    (reg : psh (obstacleTest E P b t)) (scale : AffineScaling psh localMA N)
    (locality : localMA (E.domRestrict P) = (MA P).comap (Subtype.val : E → X))
    (fin : relativeCapacity psh localMA (Subtype.val ⁻¹' F) ≠ ⊤) :
    MA P F ≠ ⊤ ∧
      (MA P).real F ≤ t ^ N * (relativeCapacity psh localMA (Subtype.val ⁻¹' F)).toReal := by
  refine obstacle_mass_on Subtype.val ht (fun x : E => level x x.property)
    lower upper reg scale ?_ fin
  rw [show P ∘ (Subtype.val : E → X) = E.domRestrict P from rfl,locality,
    (MeasurableEmbedding.subtypeVal meas).comap_apply,
    Subtype.image_preimage_val, inter_eq_self_of_subset_right sub]

/-- Claim 5.18, second estimate. In the ball X the first open set is
the complement of the *closure* of E. The exceptional set may include
irregular boundary points of E. No assumption on its ambient volume
is used, only nullity for the measure of the envelope. -/
theorem obstacle_outside [TopologicalSpace X] {μ : Measure X}
    (outer : μ (closure E)ᶜ = 0) (inner : μ ({x | P x < -b} \ F) = 0)
    (exceptional : μ Z = 0) (level : ∀ x ∈ closure E \ Z, h x = -1) :
    μ ({x | P x < (b • h) x} \ F) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [level_of_support outer exceptional level,
    measure_eq_zero_iff_ae_notMem.mp inner] with x hx he
  simpa only [Pi.smul_apply, smul_eq_mul, mem_sdiff, mem_ofPred_eq, hx, mul_neg_one] using he

end Kahler.InverseCapacity
