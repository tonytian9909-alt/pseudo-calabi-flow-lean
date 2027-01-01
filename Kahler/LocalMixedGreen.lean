module

public import Kahler.LocalPencilGreen
public import Kahler.IntegralCoefficients
public import Kahler.PositiveCofactorPencil
import Kahler.CoverSegment
import Mathlib.Tactic.Ring

/-! # Integration by parts for every mixed complex Hessian coefficient

All determinants are in Euclidean coordinate units. Coefficients include
their binomial multiplicities. The volume is fixed while the matrix in
Green's identity varies with a positive parameter.
-/
@[expose] public section
noncomputable section
namespace Kahler.LocalMixed
open MatrixCalculus ComplexCoordinates ComplexHessian MeasureTheory Set
open PotentialChart (complexify)
open Polynomial hiding X
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
local notation "M" => Matrix ι ι ℂ

/-- The real determinant polynomial, including values at singular matrices. -/
def pencil (G Θ : M) : Polynomial ℝ := (det_pencil_poly G Θ).choose

theorem eval_pencil (G Θ : M) (t : ℝ) :
    (pencil G Θ).eval t = (G + t • Θ).det.re :=
  ((det_pencil_poly G Θ).choose_spec.2 t).symm

theorem coeff_zero (G Θ : M) : (pencil G Θ).coeff 0 = G.det.re := by
  rw [coeff_zero_eq_eval_zero,eval_pencil,zero_smul,add_zero]

/-- The polynomial of the cofactor contraction in a test direction. -/
def variation (G Θ A : M) : Polynomial ℝ := (det_trace_pencil_poly G Θ A).choose

theorem eval_variation {G Θ : M} (hg : G.PosDef) (ht : Θ.PosSemidef) (A : M)
    (t : ℝ) (pt : 0 < t) :
    (variation G Θ A).eval t =
      (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * A).trace.re :=
  ((det_trace_pencil_poly G Θ A).choose_spec.2 t (hg.add_posSemidef (ht.smul pt.le)).det_pos).symm

/-- Matrix of the complex Hessian in the ambient coordinates. -/
abbrev form (u : W → ℝ) := gram X Y (complexify u)

private def test (G Θ A : M) (s : ℝ) := C s * variation G Θ A

private theorem test_degree (G Θ A : M) (s : ℝ) : (test G Θ A s).natDegree ≤ Fintype.card ι :=
  (natDegree_C_mul_le _ _).trans ((det_trace_pencil_poly G Θ A).choose_spec.1.trans
    (Nat.sub_le _ _))

private theorem test_coeff (G Θ A : M) (s : ℝ) (k : ℕ) :
    (test G Θ A s).coeff k = s * (variation G Θ A).coeff k :=
  coeff_C_mul _

variable (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)}
  {P v h : (ι → ℂ) → ℝ}

private theorem sample (op : IsOpen U) (hp : ContDiffOn ℝ 3 P U)
    (hg : ∀ x ∈ U, (form P x).PosDef) (hv : ContDiffOn ℝ 3 v U)
    (ht : ∀ x ∈ U, (form v x).PosSemidef)
    (hh : ContDiffOn ℝ 2 h U) (hc : HasCompactSupport h) (hs : tsupport h ⊆ U)
    (t : ℝ) (pt : 0 < t) :
    let l := fun x => (test (form P x) (form v x) (form v x) (h x)).eval t
    let r := fun x => (test (form P x) (form v x) (form h x) (v x)).eval t
    IntegrableOn l U ν ∧ IntegrableOn r U ν ∧ (∫ x in U, l x ∂ν) = ∫ x in U, r x ∂ν := by
  let F := fun x => 1 * P x + t * v x
  have hf : ContDiffOn ℝ 3 F U := (contDiffOn_const.mul hp).add (contDiffOn_const.mul hv)
  have eq (x) (hx : x ∈ U) : form F x = form P x + t • form v x := by
    have nh := op.mem_nhds hx
    simpa only [one_smul] using gram_real_linear X Y 1 t
      (contDiff_ofReal ((hp.contDiffAt nh).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
      (contDiff_ofReal ((hv.contDiffAt nh).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
  have pos (x) (hx : x ∈ U) : (form F x).PosDef := by
    rw [eq x hx]
    exact (hg x hx).add_posSemidef ((ht x hx).smul pt.le)
  have eval (u w : W → ℝ) :
      (fun x => (test (form P x) (form v x) (form w x) (u x)).eval t) =ᵐ[ν.restrict U]
        fun x => u x * (form F x).det.re * ((form F x)⁻¹ * form w x).trace.re := by
    filter_upwards [ae_restrict_mem op.measurableSet] with x hx
    rw [test,eval_mul,eval_C,eval_variation (hg x hx) (ht x hx) _ t pt,eq x hx,mul_assoc]
  have v2 := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨il,ir⟩ := local_pencil_integrable ν op hf pos v2 hh hc hs
  refine ⟨Integrable.congr il (eval h v).symm,Integrable.congr ir (eval v h).symm,?_⟩
  exact (integral_congr_ae (eval h v)).trans ((local_pencil_green ν op hf pos v2 hh hc hs).trans
    (integral_congr_ae (eval v h)).symm)

/-- Move the Hessian across a compact test, at any mixed order. The
polynomial coefficients are integrable on U even for an unbounded U. -/
theorem green (op : IsOpen U) (hp : ContDiffOn ℝ 3 P U)
    (hg : ∀ x ∈ U, (form P x).PosDef) (hv : ContDiffOn ℝ 3 v U)
    (ht : ∀ x ∈ U, (form v x).PosSemidef)
    (hh : ContDiffOn ℝ 2 h U) (hc : HasCompactSupport h) (hs : tsupport h ⊆ U) (k : ℕ) :
    let l := fun x => h x * (variation (form P x) (form v x) (form v x)).coeff k
    let r := fun x => v x * (variation (form P x) (form v x) (form h x)).coeff k
    IntegrableOn l U ν ∧ IntegrableOn r U ν ∧ (∫ x in U, l x ∂ν) = ∫ x in U, r x ∂ν := by
  let p := fun x => test (form P x) (form v x) (form v x) (h x)
  let q := fun x => test (form P x) (form v x) (form h x) (v x)
  let μ := ν.restrict U
  have pair := sample ν op hp hg hv ht hh hc hs
  have ip := integrable_coeff_of_eval (p := p) (μ := μ)
    (ae_of_all _ fun _ => test_degree _ _ _ _) (fun t h => (pair t h).1) k
  have iq := integrable_coeff_of_eval (p := q) (μ := μ)
    (ae_of_all _ fun _ => test_degree _ _ _ _) (fun t h => (pair t h).2.1) k
  have zero : (∫ x, (p x - q x).coeff k ∂μ) = 0 := by
    apply integral_coeff_eq_zero_of_eval (p := fun x => p x - q x) (n := Fintype.card ι)
    · exact ae_of_all _ fun _ => (natDegree_sub_le _ _).trans
        (max_le (test_degree _ _ _ _) (test_degree _ _ _ _))
    · intro t pt
      simp only [eval_sub]
      exact (pair t pt).1.sub (pair t pt).2.1
    · intro t pt
      obtain ⟨il,ir,e⟩ := pair t pt
      simp only [eval_sub]
      rw [integral_sub il ir]
      exact sub_eq_zero.mpr e
  simp only [coeff_sub] at zero
  rw [integral_sub ip iq,sub_eq_zero] at zero
  simpa only [p,q,test_coeff,μ,IntegrableOn] using And.intro ip (And.intro iq zero)

end Kahler.LocalMixed
