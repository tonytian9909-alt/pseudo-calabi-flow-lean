module

public import Kahler.QuadraticBarrier
public import Kahler.CapacityComparison
public import Kahler.LocalMASmooth
import Kahler.Dbar.FlatDbar
import Kahler.LocalMAAffine
import Mathlib.Tactic.Positivity

/-! # Common mass bounds above a quadratic barrier

Tian–Zheng, Claim 5.17. The comparison is strict at every interior
point. Its boundary hypothesis follows from compact negative sublevels.
The mass used here is in full exterior-power units.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory MixedGradient LocalMixed
open scoped ComplexOrder ContDiff

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {A : (X → ℝ) → Prop}
  {MA : (X → ℝ) → Measure X} {u v : X → ℝ}

/-- The comparison set fills the domain, without a boundary regularity
condition on the upper function. -/
theorem SublevelComparison.total_mass_le (cmp : SublevelComparison A MA)
    (pu : A u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) (pv : A v) (bv : ∃ C : ℝ, ∀ x, |v x| ≤ C)
    (bd : ZeroLowerBoundary u) (lt : ∀ x, u x < v x) (neg : ∀ x, v x ≤ 0) :
    MA v univ ≤ MA u univ := by
  obtain ⟨a,ha⟩ := bu
  obtain ⟨b,hb⟩ := bv
  have both (x) : |u x| ≤ max a b ∧ |v x| ≤ max a b :=
    ⟨(ha x).trans (le_max_left _ _), (hb x).trans (le_max_right _ _)⟩
  have all : {x | u x < v x} = univ := eq_univ_iff_forall.mpr lt
  rw [← all]
  refine cmp u v pu pv ⟨_,both⟩ ?_
  intro ε he
  obtain ⟨K,ck,low⟩ := bd ε he
  exact ⟨K,ck,fun x hx => (neg x).trans (neg_le_iff_add_nonneg.mp (low x hx))⟩

end

variable {m : ℕ}
variable (q : Fin m → ℂ) {R L a : ℝ}
variable {MA : (quadraticDomain q R → ℝ) → Measure (quadraticDomain q R)}

/-- Compact sublevels give the boundary comparison at every scale. -/
theorem quadraticBarrier_boundary (ha : 0 < a) : ZeroLowerBoundary (a • quadraticBarrier q R) := by
  intro ε he
  let K := {x | x ∈ quadraticDomain q R ∧ mass (x - q) - R ≤ -ε / a}
  have ck : IsCompact K :=
    (quadraticDomain_exhaustion q R).2.2.2 _ (div_neg_of_neg_of_pos (neg_neg_of_pos he) ha)
  have sub : K ⊆ quadraticDomain q R := fun _ hx => hx.1
  refine ⟨Subtype.val ⁻¹' K,Topology.IsInducing.subtypeVal.isCompact_preimage' ck
    (by rwa [Subtype.range_coe]),?_⟩
  intro x hx
  exact le_of_not_ge fun h : a * quadraticBarrier q R x ≤ -ε =>
    hx ⟨x.property,(le_div_iff₀' ha).mpr h⟩

/-- A positive multiple of the exhaustion has a constant density.
Shifting the centre changes neither this density nor its units. -/
theorem quadraticBarrier_mass (hr : 0 < R) (ma : LocalOperator (quadraticDomain q R) MA) (ha : 0 < a) :
    MA (a • quadraticBarrier q R) univ =
      ENNReal.ofReal (a^m * ((m.factorial:ℝ) * 2^m)) * volume (quadraticDomain q R) := by
  have op := (hyperconvex_quadraticDomain q hr).isOpen
  obtain ⟨sm,p,_,_⟩ := quadraticDomain_exhaustion q R
  let f (x : Fin m → ℂ) := a * (mass (x - q) - R)
  have reg : ContDiff ℝ ∞ f := contDiff_const.mul sm
  have ps : ContinuousPSHOn (quadraticDomain q R) f := by
    simpa only [f,add_zero] using p.const_mul_add ha 0
  have bh := (quadraticBarrier_spec q R).1.smul ha.le
  have test : IsLocalMA ((quadraticDomain q R).domRestrict f) (MA (a • quadraticBarrier q R)) :=
    ma _ bh.1 bh.2
  have hess (x : Fin m → ℂ) : form f x = a • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have eq : f = fun y => a * mass (y - q) + -(a*R) := by
      funext y
      unfold f
      rw [mul_sub,sub_eq_add_neg]
    rw [eq,form_add_const]
    exact gram_centered_mass a q x
  rw [test.smooth_density op reg ps]
  simp only [hess,topWedgeDensity_smul,topWedgeDensity_eq Matrix.PosSemidef.one,
    Fintype.card_fin,Matrix.det_one,Complex.one_re,mul_one,withDensity_const,smul_apply,
    smul_eq_mul,(MeasurableEmbedding.subtypeVal op.measurableSet).comap_apply,
    image_univ,Subtype.range_coe]

/-- The total mass estimate with any strictly larger coefficient.
The scaling exponent is fixed before converting to real masses. -/
theorem quadratic_mass_le (hr : 0 < R) (ma : LocalOperator (quadraticDomain q R) MA)
    (cmp : SublevelComparison (psh (quadraticDomain q R)) MA)
    {b : ℝ} (ha : 0 < a) (larger : b < a) {f : quadraticDomain q R → ℝ}
    (hf : boundedPSH (quadraticDomain q R) f)
    (low : b • quadraticBarrier q R ≤ f) (neg : ∀ x, f x ≤ 0) :
    MA f univ ≤ ENNReal.ofReal (a^m * ((m.factorial:ℝ) * 2^m)) * volume (quadraticDomain q R) := by
  obtain ⟨p,_,strict⟩ := quadraticBarrier_spec q R
  have bh := p.smul ha.le
  have lt (x) : (a • quadraticBarrier q R) x < f x :=
    (mul_lt_mul_of_neg_right larger (strict x)).trans_le (low x)
  rw [← quadraticBarrier_mass q hr ma ha]
  exact cmp.total_mass_le bh.1 bh.2 hf.1 hf.2 (quadraticBarrier_boundary q ha) lt neg

/-- One upper bound covers the original functions and all collar
truncations. Its value depends only on the domain and L. -/
theorem quadratic_mass_bound (hr : 0 < R) (ma : LocalOperator (quadraticDomain q R) MA)
    (cmp : SublevelComparison (psh (quadraticDomain q R)) MA) (hl : 0 < L) :
    ∃ M : ℝ, ∀ f, boundedPSH (quadraticDomain q R) f →
      (2*L) • quadraticBarrier q R ≤ f → (∀ x, f x ≤ 0) →
      IsFiniteMeasure (MA f) ∧ (MA f).real univ ≤ M := by
  let M := ENNReal.ofReal ((3*L)^m * ((m.factorial:ℝ) * 2^m)) * volume (quadraticDomain q R)
  have vol : volume (quadraticDomain q R) ≠ ⊤ :=
    ne_top_of_le_ne_top (quadraticDomain_bounded q R).isCompact_closure.measure_lt_top.ne
      (measure_mono subset_closure)
  have fin : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top vol
  refine ⟨M.toReal, fun f hf low neg => ?_⟩
  have gt : 2*L < 3*L := mul_lt_mul_of_pos_right (by norm_num) hl
  have le := quadratic_mass_le q hr ma cmp (by positivity) gt hf low neg
  exact ⟨⟨le.trans_lt (lt_top_iff_ne_top.mpr fin)⟩,ENNReal.toReal_mono fin le⟩

end Kahler.InverseCapacity
