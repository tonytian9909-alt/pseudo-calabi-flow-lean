module

public import Kahler.Pluripotential.LocalContinuousWedgeProduct
import Kahler.CoverSegment

/-! # Affine changes of a potential in a local Monge–Ampère pairing

The exterior power is homogeneous even for a signed real scale. The
positive scale in the weak limit is needed for the comparison property
and the ordering of the approximating sequence. All functions paired
with the measures are supported strictly inside the coordinate domain.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates ComplexHessian LocalMixed MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff

/-- In the exterior algebra the degree of homogeneity counts factors,
independently of the degree of each factor. -/
theorem wedgePower_smul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {k : ℕ} (n : ℕ) (s : R) (η : ⋀[R]^k V) :
    wedgePower n (s • η) = s^n • wedgePower n η := by
  apply Subtype.ext
  exact smul_pow s (η : ExteriorAlgebra R V) n

theorem ComplexCoordinates.fundamentalExterior_smul {ι : Type*} [Fintype ι]
    (s : ℝ) (A : Matrix ι ι ℂ) :
    fundamentalExterior (s • A) = s • fundamentalExterior A := by
  rw [fundamentalExterior, ← fundamentalCLM_apply, map_smul]
  exact map_smul formEquiv s (fundamental A).toAlternatingMap

/-- Homogeneity in exterior-power units does not require a positive
matrix, a nonzero determinant or a nonempty index set. -/
theorem topWedgeDensity_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (A : Matrix ι ι ℂ) :
    topWedgeDensity (s • A) = s^Fintype.card ι * topWedgeDensity A := by
  rw [topWedgeDensity, fundamentalExterior_smul, wedgePower_smul,
    evaluateForm, map_smul, LinearMap.smul_apply]
  rfl

/-- Apply the inverse affine map to each harmonic majorant. This proof
needs neither differentiability of the potential nor openness of U. -/
theorem ContinuousPSHOn.const_mul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {u : E → ℝ} (p : ContinuousPSHOn U u) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    ContinuousPSHOn U (fun x => s * u x + d) := by
  refine ⟨(continuousOn_const.mul p.cont).add continuousOn_const,?_⟩
  intro x v hv r hr inside h ch hh edge t ht
  have eq (z : ℂ) : s * u (x + z • v) + d ≤ h z ↔
      u (x + z • v) ≤ s⁻¹ * (h z - d) := by
    rw [le_inv_mul_iff₀ hs,le_sub_iff_add_le]
  exact (eq t).mpr (p.compare x v hv r hr inside (fun z => s⁻¹ * (h z - d))
    (continuousOn_const.mul (ch.sub continuousOn_const))
    (hh.sub (harmonicOnNhd_const d)).const_smul
    (fun z hz => (eq z).mp (edge z hz)) t ht)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

/-- Only the slope contributes to the complex Hessian. -/
theorem LocalMixed.form_const_mul_add {f : W → ℝ} {x : W} (hf : ContDiffAt ℝ 2 f x)
    (s d : ℝ) : form (fun y => s * f y + d) x = s • form f x := by
  rw [form_add_const]
  have h := contDiff_ofReal hf
  simpa only [zero_mul,add_zero,zero_smul] using
    gram_real_linear X Y s 0 (v := f) (w := f) h h

/-- The density identity can be integrated against signed tests. -/
theorem LocalMixed.integral_topWedge_const_mul_add {f : W → ℝ} (hf : ContDiff ℝ 2 f)
    (s d : ℝ) (b : W → ℝ) (ρ : Measure W) :
    (∫ y, b y * topWedgeDensity (form (fun x => s * f x + d) y) ∂ρ) =
      s^Fintype.card ι * ∫ y, b y * topWedgeDensity (form f y) ∂ρ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [form_const_mul_add hf.contDiffAt, topWedgeDensity_smul, mul_left_comm]

end

namespace InverseCapacity
variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {v : Ω → ℝ} {μ ν : Measure Ω}
local notation "B" => (Fin m → ℂ)

/-- Transform a single family of decreasing tests for both local
measures. The extension takes a fixed exterior value, so the affine
identity for the limit is only used at points of the original domain. -/
theorem IsLocalMA.affine_pairing (hv : IsLocalMA v μ) {s d : ℝ} (hs : 0 < s)
    (hw : IsLocalMA (fun x => s * v x + d) ν) {K : Set B} (ck : IsCompact K) (sub : K ⊆ Ω)
    (g : ℕ → B → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (g j))
    (p : ∀ j, ContinuousPSHOn (interior K) (g j))
    (lim : ∀ x ∈ interior K, Antitone (fun j => g j x) ∧
      Tendsto (fun j => g j x) atTop (𝓝 (extension Ω v x)))
    {b : B → ℝ} (reg : ContDiff ℝ ∞ b) (supp : tsupport b ⊆ interior K) :
    (∫ x : Ω, b x ∂ν) = s^m * (∫ x : Ω, b x ∂μ) := by
  have cl := closure_minimal (interior_subset (s := K)) ck.isClosed
  have cc := ck.of_isClosed_subset isClosed_closure cl
  let f (j : ℕ) (x : B) := s * g j x + d
  have conv (x) (hx : x ∈ interior K) :
      Antitone (fun j => f j x) ∧ Tendsto (fun j => f j x) atTop
        (𝓝 (extension Ω (fun z => s * v z + d) x)) := by
    obtain ⟨a,l⟩ := lim x hx
    have mem := sub (interior_subset hx)
    rw [extension_of_mem mem] at l ⊢
    exact ⟨fun _ _ ij => add_le_add_left (mul_le_mul_of_nonneg_left (a ij) hs.le) d,
      (l.const_mul s).add_const d⟩
  have base := hv.weak _ isOpen_interior cc (cl.trans sub) g sm p lim b reg supp
  have scaled := hw.weak _ isOpen_interior cc (cl.trans sub) f
    (fun j => (contDiff_const.mul (sm j)).add contDiff_const)
    (fun j => (p j).const_mul_add hs d) conv b reg supp
  refine tendsto_nhds_unique scaled ((base.const_mul (s^m)).congr ?_)
  intro j
  simpa only [Fintype.card_fin] using
    (integral_topWedge_const_mul_add ((sm j).of_le (by simp)) s d b volume).symm

end InverseCapacity
end Kahler
