module

public import PCF.ShortTime.GaugeTranslation
import PCF.Equation.Poisson.CanonicalTransport

/-! # The pseudo-Calabi equation with Chen–Zheng's (3.7) and (3.8)

The formulation uses neither a projection nor a pressure solver. It
includes the initial right derivative in the weak space. The second
exponential identity follows from the equation and conservation of
volume on the entire admissible cone.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- Chen–Zheng (5.1). The two exponential identities are relative to
the fixed background probability. The pressure is in the strong space. -/
def ExponentialEvolves (u : ℝ → E) (I : Set ℝ) : Prop :=
  ContinuousOn u I ∧ MapsTo u I c.domain ∧
    ∀ t ∈ I, ∃ (p : E) (w : F),
      c.lap (u t) p = c.canonicalRicci (u t) - c.family.b.meanScalar ν • ι c.unit ∧
      (∫ x, Real.exp (c.ev x (ι p)) ∂c.family.b.probability ν) = 1 ∧
      HasDerivWithinAt (fun s => ι (u s)) w I t ∧ w = c.canonicalLog (u t) - ι p ∧
      (∫ x, Real.exp (c.ev x w + c.ev x (ι p)) ∂c.family.b.probability ν) = 1

theorem exponential_density_mass {z : E} (hz : z ∈ c.domain) :
    (∫ x, Real.exp (c.ev x (c.canonicalLog z)) ∂c.family.b.probability ν) = 1 := by
  let := c.completeStrong
  have h := c.integral_one ν hz
  rw [integralAt, WeightedAverage.functional_one] at h
  exact h

variable (x₀ : X) (heat : c.FrozenHeat)

abbrev exponentialOperator :=
  (c.exponentialPoisson ν x₀ (c.solvable_of_heat ν heat)).evolution ι c.canonicalLog

abbrev changeGauge :
    ChangeGauge (c.operator ν x₀ heat) (c.exponentialOperator ν x₀ heat) :=
  c.poissonChange ν x₀ (c.solvable_of_heat ν heat)

theorem exponentialEvolves_iff (u : ℝ → E) (I : Set ℝ) :
    c.ExponentialEvolves ν u I ↔ (c.exponentialOperator ν x₀ heat).Solution u I := by
  let sol := c.solvable_of_heat ν heat
  let P := c.exponentialPoisson ν x₀ sol
  constructor
  · rintro ⟨cont,adm,e⟩
    refine ⟨cont,adm,fun t ht => ?_⟩
    obtain ⟨p,w,lap,gauge,der,rfl,_⟩ := e t ht
    rw [← (c.exponential_pressure_iff ν x₀ sol (adm ht) p).mpr ⟨lap,gauge⟩] at der
    exact der
  · intro h
    refine ⟨h.cont,h.adm,fun t ht => ?_⟩
    obtain ⟨lap,gauge⟩ :=
      (c.exponential_pressure_iff ν x₀ sol (h.adm ht) (P.pressure (u t))).mp rfl
    refine ⟨_,c.canonicalLog (u t) - ι (P.pressure (u t)),lap,gauge,h.deriv t ht,rfl,?_⟩
    simp only [map_sub,sub_add_cancel]
    exact c.exponential_density_mass ν (h.adm ht)

theorem exponential_cauchy : (c.exponentialOperator ν x₀ heat).Theory := by
  let := c.completeStrong
  let := c.completeWeak
  exact (c.exponentialPoisson ν x₀ (c.solvable_of_heat ν heat)).theory ι c.smooth_canonicalLog
    fun _ hu => heat.interval ν hu

/-- A finite solution from the energy formulation gives one with
both exponential normalizations, using the same initial potential. -/
theorem to_exponential {u : ℝ → E} {T : ℝ} (s : c.Evolves ν u (Icc 0 T)) :
    c.ExponentialEvolves ν ((c.changeGauge ν x₀ heat).adjust u) (Icc 0 T) :=
  (c.exponentialEvolves_iff ν x₀ heat _ _).mpr
    ((c.changeGauge ν x₀ heat).transfer ((c.evolves_iff ν x₀ heat _ _).mp s))

/-- Inverting the gauge transformation on the same interval gives
the original potential, not just the same complex Hessian. -/
theorem of_exponential {u : ℝ → E} {T : ℝ} (s : c.ExponentialEvolves ν u (Icc 0 T)) :
    let d := c.changeGauge ν x₀ heat
    c.Evolves ν (d.symm.adjust u) (Icc 0 T) ∧ EqOn (d.adjust (d.symm.adjust u)) u (Icc 0 T) := by
  intro d
  have h := (c.exponentialEvolves_iff ν x₀ heat _ _).mp s
  refine ⟨(c.evolves_iff ν x₀ heat _ _).mpr (d.symm.transfer h),fun t ht => ?_⟩
  exact d.symm.round_trip (h.adm.mono_left (Icc_subset_Icc_right ht.2)) ht.1

/-- Equation (7.1) in the same potential as the energy-gauge flow.
The exponential pressure uses the fixed probability. Its correction
is the moving average of the uncentered velocity. -/
def CenteredEvolves (u : ℝ → E) (I : Set ℝ) : Prop :=
  ContinuousOn u I ∧ MapsTo u I c.domain ∧
    ∀ t ∈ I, ∃ p : E,
      c.lap (u t) p = c.canonicalRicci (u t) - c.family.b.meanScalar ν • ι c.unit ∧
      (∫ x, Real.exp (c.ev x (ι p)) ∂c.family.b.probability ν) = 1 ∧
      let v := c.canonicalLog (u t) - ι p
      let k := c.integralAt ν (u t) (c.scalar v)
      let w := v - k • ι c.unit
      HasDerivWithinAt (fun s => ι (u s)) w I t ∧
      (∫ x, Real.exp (c.ev x w + c.ev x (ι p) + k) ∂c.family.b.probability ν) = 1

/-- Rewriting (7.1) does not require any elliptic or heat solvability.
Each direction changes only the pressure witness. -/
theorem centeredEvolves_iff (u : ℝ → E) (I : Set ℝ) :
    c.CenteredEvolves ν u I ↔ c.Evolves ν u I := by
  let := c.completeStrong
  have mean {z : E} (hz : z ∈ c.domain) (p : E) :
      c.integralAt ν z (c.scalar (c.canonicalLog z - ι p)) = -(c.gauge ν).value (z,p) := by
    rw [c.gauge_value ν hz, ← map_neg, ← map_neg, neg_sub]
  constructor
  · rintro ⟨cont,adm,h⟩
    refine ⟨cont,adm,fun t ht => ?_⟩
    obtain ⟨p,lap,_,der,_⟩ := h t ht
    let k := c.integralAt ν (u t) (c.scalar (c.canonicalLog (u t) - ι p))
    refine ⟨p + k • c.unit,?_,?_,?_⟩
    · rw [map_add,map_smul,c.lap_unit (adm ht),smul_zero,add_zero,lap]
    · rw [(c.gauge ν).shift _ (adm ht),show k = _ from mean (adm ht) p,add_neg_cancel]
    · rw [map_add,map_smul,← sub_sub]
      exact der
  · rintro ⟨cont,adm,h⟩
    refine ⟨cont,adm,fun t ht => ?_⟩
    obtain ⟨q,lap,gauge,der⟩ := h t ht
    let k := (c.exponentialGauge ν).value (u t,q)
    let p := q + (-k) • c.unit
    have avg : c.integralAt ν (u t) (c.scalar (c.canonicalLog (u t) - ι p)) = k := by
      rw [mean (adm ht), (c.gauge ν).shift _ (adm ht),gauge,zero_add,neg_neg]
    refine ⟨p,?_,?_,?_⟩
    · rw [show p = _ from rfl,map_add,map_smul,c.lap_unit (adm ht),smul_zero,add_zero,lap]
    · rw [← c.exponentialGauge_zero ν (u t), (c.exponentialGauge ν).shift _ (adm ht)]
      exact add_neg_cancel k
    · dsimp only
      rw [avg,show p = _ from rfl,map_add,map_smul,neg_smul,← sub_eq_add_neg,
        sub_sub_eq_add_sub,sub_right_comm,add_sub_cancel_right]
      refine ⟨der,?_⟩
      simp only [map_sub,map_smul,c.ev_unit,smul_eq_mul,mul_one,sub_add_sub_cancel,sub_add_cancel]
      exact c.exponential_density_mass ν (adm ht)

end PCF.Flow.CoverChart
