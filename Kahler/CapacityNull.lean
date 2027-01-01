module

public import Kahler.LocalMAIdentification

/-! # Zero capacity and the static energy of a relative extremal

For a bounded PSH function the null-set conclusion of (5.33) uses its
own normalization. For a negative extremal the translated test also
determines the measure of every positive multiple. Concentration on
the contact set then computes the energy without a variation formula.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory

section
variable {X : Type*} [MeasurableSpace X] {N : ℕ} {PSH : (X → ℝ) → Prop}
  {MA : (X → ℝ) → Measure X} {h : X → ℝ} {F G Z : Set X} {c : ℝ}

theorem relativeCapacity_mono (sub : F ⊆ G) :
    relativeCapacity PSH MA F ≤ relativeCapacity PSH MA G :=
  relativeCapacity_le_iff.mpr fun _ hv => (measure_mono sub).trans (hv.mass_le MA G)

/-- Recover homogeneity for a negative potential from the scaling
rule on unit-interval tests, using the same translated test twice. -/
theorem AffineScaling.smul_of_add_one (scale : AffineScaling PSH MA N)
    (test : CapacityTest PSH (fun x => h x + 1)) (s : ℝ) (hs : 0 < s) :
    MA (s • h) = ENNReal.ofReal (s^N) • MA h := by
  have shift : MA h = MA (fun x => h x + 1) := by
    simpa only [one_mul, add_neg_cancel_right, one_pow, ENNReal.ofReal_one, one_smul]
      using scale _ test 1 (-1) zero_lt_one
  rw [shift]
  simpa only [mul_add, mul_one, add_neg_cancel_right] using! scale _ test s (-s) hs

/-- Equality of total and contact-set masses gives concentration.
The exceptional set needs to be null only for this one measure. -/
theorem AffineScaling.extremal (scale : AffineScaling PSH MA N)
    (test : CapacityTest PSH (fun x => h x + 1)) (pos : 0 < c)
    (meas : MeasurableSet F) (total : MA h univ = ENNReal.ofReal c)
    (mass : MA h F = ENNReal.ofReal c) (exceptional : MA h Z = 0)
    (eq : ∀ x ∈ F \ Z, h x = -1) : Extremal MA N h c := by
  have support : MA h Fᶜ = 0 := by
    rw [measure_compl meas (mass.trans_ne ENNReal.ofReal_ne_top), total, mass, tsub_self]
  refine ⟨pos, fun x => neg_le_iff_add_nonneg.mpr (test.2 x).1, ?_,
    level_of_support support exceptional eq, scale.smul_of_add_one test⟩
  rw [measureReal_def, total, ENNReal.toReal_ofReal pos.le]

theorem Extremal.energy_eq (e : Extremal MA N h c) : energy MA h = c := by
  simpa only [one_smul, one_pow, one_mul] using e.scaled_energy zero_lt_one

end

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {MA : (Ω → ℝ) → Measure Ω}
  {v h : Ω → ℝ} {C c : ℝ} {F G Z : Set Ω}

/-- The null-set implication of (5.33) for the local operator. -/
theorem LocalOperator.mass_zero (ma : LocalOperator Ω MA) (op : IsOpen Ω) (p : psh Ω v)
    (pos : 0 < C) (bound : ∀ x, |v x| ≤ C)
    (zero : relativeCapacity (psh Ω) MA F = 0) : MA v F = 0 :=
  (ma.affineScaling op).mass_zero pos bound (p.normalize pos bound).1 zero

theorem LocalOperator.mass_zero_of_subset (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (p : psh Ω v) (pos : 0 < C) (bound : ∀ x, |v x| ≤ C)
    (sub : F ⊆ G) (zero : relativeCapacity (psh Ω) MA G = 0) : MA v F = 0 :=
  ma.mass_zero op p pos bound (bot_unique ((relativeCapacity_mono sub).trans_eq zero))

/-- Equality to -1 on the compact set may fail on a capacity-zero subset. -/
theorem LocalOperator.extremal (ma : LocalOperator Ω MA) (op : IsOpen Ω) (p : psh Ω h)
    (bd : ∀ x, h x ∈ Icc (-1 : ℝ) 0) (pos : 0 < c) (compact : IsCompact F)
    (total : MA h univ = ENNReal.ofReal c) (mass : MA h F = ENNReal.ofReal c)
    (zero : relativeCapacity (psh Ω) MA Z = 0) (eq : ∀ x ∈ F \ Z, h x = -1) :
    Extremal MA m h c := by
  have bound (x : Ω) : |h x| ≤ 1 := abs_le.mpr ⟨(bd x).1, (bd x).2.trans zero_le_one⟩
  exact (ma.affineScaling op).extremal (p.capacityTest_add_one bd) pos compact.measurableSet
    total mass (ma.mass_zero op p zero_lt_one bound zero) eq

end Kahler.InverseCapacity
