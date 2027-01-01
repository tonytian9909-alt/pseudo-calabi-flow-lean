module

public import LCMA.NormalizedSource
public import LCMA.SmoothEstimates
public import Kahler.Pluripotential.LocalContinuousWedgeProduct
public import Kahler.BoundedPSH
import Kahler.LocalMAIdentification
public import Kahler.RelativeSupremum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Condition (A) for a normalized residual

Tian–Zheng, Definition 5.10 and Corollary 1.8(ii). The capacity profile
and coordinate cover are fixed before choosing the density. We convert
the probability measure and the i∂∂̄ capacity to the exterior volume and
2i∂∂̄ capacity used by Kołodziej (Acta Math. 180, §2.1). Only the
complex Monge–Ampère existence theorem and its uniform oscillation
estimate are imported as one additional hypothesis.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover Kahler.InverseCapacity MeasureTheory Filter Set
open scoped ENNReal Topology Manifold ContDiff ComplexOrder

variable {n : ℕ}

/-- The extension of h to nonpositive arguments has no effect on the
condition. One may use 1 there. No continuity or strict increase is needed. -/
structure CapacityProfile (n : ℕ) where
  A : ℝ
  h : ℝ → ℝ
  positive : 0 < A
  increasing : Monotone h
  lower : ∀ y : ℝ, 0 < y → 1 < h y
  tail : IntegrableOn (fun y : ℝ => (y * (h y) ^ (n:ℝ)⁻¹)⁻¹) (Ici 1)

namespace CapacityProfile

/-- The definition includes the zero-capacity convention. -/
def bound (d : CapacityProfile n) (c : ℝ) : ℝ :=
  d.A * c / d.h ((c ^ (n:ℝ)⁻¹)⁻¹)

@[simp] theorem bound_zero (d : CapacityProfile n) : d.bound 0 = 0 := by
  simp [bound]

/-- The change of capacity unit replaces h(y) by h(2y). The new
tail is bounded by the original tail, with no smoothness of h. -/
def exterior (d : CapacityProfile n) {V : ℝ} (pos : 0 < V) : CapacityProfile n where
  A := V * d.A / 2^n
  h y := d.h (2*y)
  positive := div_pos (mul_pos pos d.positive) (by positivity)
  increasing := fun _ _ le => d.increasing (mul_le_mul_of_nonneg_left le zero_le_two)
  lower := fun y hy => d.lower _ (mul_pos zero_lt_two hy)
  tail := by
    have meas : Measurable (fun y : ℝ => d.h (2*y)) :=
      d.increasing.measurable.comp (measurable_const.mul measurable_id)
    apply d.tail.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have py := zero_lt_one.trans_le (mem_Ici.mp hy)
    have ph := zero_lt_one.trans (d.lower y py)
    have comp := Real.rpow_le_rpow ph.le
      (d.increasing (show y ≤ 2*y by rw [two_mul]; exact le_add_of_nonneg_left py.le))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have left := mul_pos py (Real.rpow_pos_of_pos ph (n:ℝ)⁻¹)
    have le := mul_le_mul_of_nonneg_left comp py.le
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (left.trans_le le))]
    simpa only [one_div] using one_div_le_one_div_of_le left le

/-- Capacity scales by 2ⁿ, while the volume scales by V. Even at
zero capacity there is no division by a positive capacity assumption. -/
theorem exterior_bound (d : CapacityProfile n) (hn : 0 < n) {V : ℝ} (pos : 0 < V)
    {c : ℝ} (hc : 0 ≤ c) :
    (d.exterior pos).bound (2^n * c) = V * d.bound c := by
  simp only [bound,exterior,Real.mul_rpow (by positivity : (0:ℝ) ≤ 2^n) hc,
    Real.pow_rpow_inv_natCast zero_le_two hn.ne',mul_inv_rev]
  rw [mul_left_comm (2:ℝ),mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),mul_one,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  ring

end CapacityProfile

local notation "E" => (Fin n → ℂ)

/-- A bounded strictly pseudoconvex domain. Near its smooth boundary
we use a strictly plurisubharmonic defining function. -/
structure StrictPatch (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  connected : IsConnected Ω
  bounded : Bornology.IsBounded Ω
  defining : ∃ (U : Set E) (ρ : E → ℝ), IsOpen U ∧ frontier Ω ⊆ U ∧
    ContDiffOn ℝ 2 ρ U ∧ (∀ z ∈ U, z ∈ Ω ↔ ρ z < 0) ∧
    (∀ z ∈ frontier Ω, fderiv ℝ ρ z ≠ 0) ∧
    (∀ z ∈ U, (LocalMixed.form ρ z).PosDef)

/-- Pluriregularity in the negative obstacle convention. As for the
relative capacity estimates we use bounded competitors, since truncation
from below at −1 preserves the obstacle and can only raise a competitor. -/
def RegularCompact {Ω : Set E} (K : Set Ω) : Prop :=
  IsCompact K ∧ ∃ u : Ω → ℝ, UpperRegularization (relativeSup (boundedPSH Ω) K) u ∧
    ∀ x ∈ K, u x = -1

variable {κ X : Type*} [MetricSpace X] {a : ComplexCover (Fin n) κ X}

/-- A chart of the maximal holomorphic atlas. The capacity operator
is certified by its local decreasing-test definition, so arbitrary
set functions cannot serve as capacities. -/
structure CapacityChart (a : ComplexCover (Fin n) κ X) where
  e : OpenPartialHomeomorph (Fin n → ℂ) X
  compatible : letI := a.realAtlas
               e.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ∞ X
  domain : StrictPatch e.source
  MA : (e.source → ℝ) → Measure e.source
  operator : LocalOperator e.source MA

/-- An ordinary strictly pseudoconvex chart acquires a capacity
operator using only the local Bedford–Taylor existence theorem. -/
theorem CapacityChart.of_domain (bt : LocalBedfordTaylor n)
    (e : OpenPartialHomeomorph (Fin n → ℂ) X)
    (compatible : letI := a.realAtlas
                  e.symm ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ∞ X)
    (dom : StrictPatch e.source) : ∃ p : CapacityChart a, p.e = e := by
  obtain ⟨MA,operator⟩ := bt.measures dom.isOpen
  exact ⟨⟨e,compatible,dom,MA,operator⟩,rfl⟩

/-- The numerical capacity is independent of the chosen realization
of the local measure operator, including its values off PSH tests. -/
theorem CapacityChart.capacity_eq (p : CapacityChart a) (K : Set p.e.source)
    {MA : (p.e.source → ℝ) → Measure p.e.source} (ma : LocalOperator p.e.source MA) :
    relativeCapacity (psh p.e.source) p.MA K = relativeCapacity (psh p.e.source) MA K :=
  p.operator.capacity_eq ma p.domain.isOpen K

/-- Only these data enter the uniform auxiliary oscillation bound. -/
structure ConditionAData (a : ComplexCover (Fin n) κ X) where
  charts : Set (CapacityChart a)
  cover : ∀ x, ∃ p ∈ charts, x ∈ p.e.target
  profile : CapacityProfile n

variable [MeasurableSpace X] [BorelSpace X]

/-- Local capacity inequalities in a specified capacity unit. Recording
the finite value explicitly avoids applying ENNReal.toReal to infinity.
The test K lives in the patch itself. Its image carries the manifold mass. -/
def ConditionAData.controls (d : ConditionAData a) (ρ : Measure X) (factor : ℝ)
    (F : X → ℝ) : Prop :=
  ∀ p ∈ d.charts, ∀ K : Set p.e.source, RegularCompact K →
    ∃ c : ℝ, 0 ≤ c ∧ relativeCapacity (psh p.e.source) p.MA K = ENNReal.ofReal c ∧
      (∫ x in (fun z : p.e.source => p.e z) '' K, F x ∂ρ) ≤ d.profile.bound (factor * c)

/-- The approximants are strictly positive. No lower bound uniform in
j is required, and only the limit density is required to be normalized. -/
def ConditionAData.approximation (d : ConditionAData a) (ρ : Measure X) (factor : ℝ)
    (F : X → ℝ) : Prop :=
  letI := a.realAtlas
  ∃ G : ℕ → X → ℝ, (∀ j, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (G j)) ∧
    (∀ j x, 0 < G j x) ∧
    Tendsto (fun j => ∫ x, |G j x - F x| ∂ρ) atTop (𝓝 0) ∧
    ∀ j, d.controls ρ factor (G j)

/-- Definition 5.10 in probability units. -/
def ConditionA (d : ConditionAData a) (ρ : Measure X) (F : X → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ (∫ x, F x ∂ρ) = 1 ∧ d.approximation ρ 1 F

omit [BorelSpace X] in
/-- Both unit changes apply to every member of the same sequence. -/
theorem ConditionA.exterior {d : ConditionAData a} {ρ : Measure X} {F : X → ℝ}
    (h : ConditionA d ρ F) (hn : 0 < n) {V : ℝ} (pos : 0 < V) :
    let D := { d with profile := d.profile.exterior pos }
    (∫ x, F x ∂(ENNReal.ofReal V • ρ)) = V ∧
      D.approximation (ENNReal.ofReal V • ρ) (2^n) F := by
  intro D
  obtain ⟨_,mass,G,sm,positive,lim,cap⟩ := h
  refine ⟨?_,G,sm,positive,?_,fun j p hp K reg => ?_⟩
  · rw [integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul,mass,mul_one]
  · simp_rw [integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul]
    simpa only [mul_zero] using lim.const_mul V
  · obtain ⟨c,hc,eq,bound⟩ := cap j p hp K reg
    refine ⟨c,hc,eq,?_⟩
    rw [one_mul] at bound
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left bound pos.le).trans_eq
      (d.profile.exterior_bound hn pos hc).symm

variable [CompactSpace X] [Nonempty X] [Fintype κ] {b : a.Potential}

/-- Kołodziej, *The complex Monge–Ampère equation*, Acta Math. 180
(1998), §2.3 and Theorem 2.4.2. Equation (2.1.2) is imposed only on
the limit density. The cover, A and h are fixed before choosing C.
The factor two on the potential and 2ⁿ on capacity both come from ddᶜ. -/
def KolodziejConditionA (b : a.Potential) : Prop :=
  letI := a.realAtlas
  CompactSpace X → ConnectedSpace X → IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X →
    0 < n → (Form.metric b).IsKahler →
    let ρ := a.wedgeMeasure b.metric univ
    ∀ d : ConditionAData a, ∃ C : ℝ, 0 ≤ C ∧ ∀ F : X → ℝ,
      (∀ x, 0 ≤ F x) → Integrable F ρ → (∫ x, F x ∂ρ) = b.topMass →
      d.approximation ρ (2^n) F →
      ∃ ψ : C(X,ℝ), b.IsBedfordTaylor (fun x => 2 * ψ x) (weightMeasure ρ F) ∧
        ∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + C

variable [ConnectedSpace X] (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν

/-- A single oscillation bound in the project's normalization, in any
chart Haar unit. It is independent of the choice of approximants. -/
theorem KolodziejConditionA.normalized (ref : KolodziejConditionA b) (hn : 0 < n)
    (hb : b.Smooth) (d : ConditionAData a) :
    ∃ O : ℝ, 0 ≤ O ∧ ∀ F : X → ℝ, ConditionA d μ F →
      ∃ ψ : C(X,ℝ), UnitPower b ψ (weightMeasure μ F) ∧
        ∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + O := by
  obtain ⟨C,hC,solve⟩ := ref inferInstance inferInstance a.complexAtlas_smooth hn
    (Form.locallyKahler_metric hb).isKahler { d with profile := d.profile.exterior b.topMass_pos }
  refine ⟨2*C,mul_nonneg zero_le_two hC,fun F cond => ?_⟩
  rw [b.wedge_probability ν] at solve
  obtain ⟨mass,approx⟩ := cond.exterior hn b.topMass_pos
  have int := Integrable.of_integral_ne_zero (mass.trans_ne b.topMass_pos.ne')
  obtain ⟨ψ,power,l,osc⟩ := solve F cond.1 int mass approx
  rw [weightMeasure,withDensity_smul_measure] at power
  unfold UnitPower
  rw [b.wedge_mass]
  refine ⟨(2:ℝ) • ψ,power,2*l,fun x => ?_⟩
  rw [← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left (osc x).1 zero_le_two,
    mul_le_mul_of_nonneg_left (osc x).2 zero_le_two⟩

variable {w : a.Partition} {ν}

/-- Corollary 1.8(ii), with all constant choices before the moving
metric, residual, normalized solution and capacity approximants. The
continuous representative realizes the displayed supremum estimate.
Only the approximation part of Condition (A) is required, since the
Lⁿ normalization proves positivity and the mass identity. -/
theorem UniformWeakEstimates.conditionA (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (ref : KolodziejConditionA b)
    (high : n ≠ 1 → Dinew b) {l Λ : ℝ} (hl : 0 < l) (le : l ≤ Λ)
    (d : ConditionAData a) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ (u f r : X → ℝ) (K : ℝ), ChartSolution ν g u f → 0 ≤ K →
      MemLp r n μ → 0 < lpNorm r n μ →
      (∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|) →
      d.approximation μ 1 (normalizedPower μ n r) →
      ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ ‖v‖ ≤ C * (K + lpNorm r n μ) := by
  obtain ⟨s,est⟩ := e l Λ hl le
  obtain ⟨O,hO,solve⟩ := ref.normalized ν hn hb d
  refine ⟨_,s.lpConstant_pos n (hl.trans_le le) hO,fun g hg rho u f r K sol hk mem pos size cap => ?_⟩
  obtain ⟨nn,mass,_⟩ := normalizedPower_spec hn mem pos
  obtain ⟨ψ,power,osc⟩ := solve _ ⟨nn,mass,cap⟩
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨v,ae,bound,_⟩ := (est g hg rho).normalized_source sol hb dim hg
    (fun x => (rho x).2) (fun ne => high (by simpa using ne)) hk
    (r := r) (by simpa using mem) (by simpa using pos) size
    (ψ := ψ) (by simpa using power) osc
  exact ⟨v,ae,by simpa using bound⟩

end LCMA
