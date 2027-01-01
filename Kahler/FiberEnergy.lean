module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Smooth fiber integrals and energy on a complex line

Compact support in the product supplies one compact integration region
for all fibers. For the energy density it is the support of the derivative
that matters, since the power of the cutoff is zero in dimension two.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {Y : Type*}

section FiberIntegral
variable {Z : Type*} [MeasurableSpace Z] {g : Y × Z → ℝ} (μ : Measure Z)

theorem tsupport_fiberIntegral_subset [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    (hc : HasCompactSupport g) :
    tsupport (fun y => ∫ w, g (y,w) ∂μ) ⊆ Prod.fst '' tsupport g := by
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  intro y hy
  by_contra out
  have eq (w : Z) : g (y,w) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => out ⟨(y,w),h,rfl⟩)
  exact hy (by simp [eq])

/-- The parameter space need not be finite dimensional. The second
projection bounds the domains of integration uniformly in the parameter. -/
theorem contDiff_fiberIntegral [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [OpensMeasurableSpace Z]
    [IsLocallyFiniteMeasure μ] (reg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun y => ∫ w, g (y,w) ∂μ) := by
  have comp := hc.image continuous_snd
  have eq (y : Y) : ∫ w in Prod.snd '' tsupport g, g (y,w) ∂μ = ∫ w, g (y,w) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
      image_eq_zero_of_notMem_tsupport (fun h => hw ⟨(y,w),h,rfl⟩)
  simp_rw [← eq]
  exact ContDiff.parametric_integral (f := fun y w => g (y,w))
    comp Subset.rfl comp.measure_lt_top.ne reg

end FiberIntegral

/-- The fiber uses the real differential and Euclidean area on ℂ. -/
def fiberEnergyDensity (χ : Y × ℂ → ℝ) (n : ℕ) (p : Y × ℂ) : ℝ :=
  χ p ^ (n-2) * ‖fderiv ℝ (fun w => χ (p.1,w)) p.2‖ ^ 2

def fiberEnergy (χ : Y × ℂ → ℝ) (n : ℕ) (y : Y) : ℝ :=
  ∫ w : ℂ, fiberEnergyDensity χ n (y,w)

variable {χ : Y × ℂ → ℝ}

theorem fiberEnergy_nonneg (nn : ∀ p, 0 ≤ χ p) (n : ℕ) (y : Y) :
    0 ≤ fiberEnergy χ n y :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (nn _) _) (sq_nonneg _)

section Support
variable [TopologicalSpace Y]

theorem tsupport_fiberEnergyDensity_subset (χ : Y × ℂ → ℝ) (n : ℕ) :
    tsupport (fiberEnergyDensity χ n) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  rintro ⟨y,w⟩ h
  by_contra out
  have ct : Continuous (fun z : ℂ => (y,z)) := continuous_const.prodMk continuous_id
  have hz : w ∉ tsupport (fun z => χ (y,z)) :=
    notMem_tsupport_iff_eventuallyEq.mpr
      ((notMem_tsupport_iff_eventuallyEq.mp out).comp_tendsto ct.continuousAt.tendsto)
  exact h (by simp [fiberEnergyDensity,fderiv_of_notMem_tsupport ℝ hz])

theorem hasCompactSupport_fiberEnergyDensity (hc : HasCompactSupport χ) (n : ℕ) :
    HasCompactSupport (fiberEnergyDensity χ n) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fiberEnergyDensity_subset χ n)

theorem tsupport_fiberEnergy_subset [T2Space Y] (hc : HasCompactSupport χ) (n : ℕ) :
    tsupport (fiberEnergy χ n) ⊆ Prod.fst '' tsupport χ :=
  (tsupport_fiberIntegral_subset volume (hasCompactSupport_fiberEnergyDensity hc n)).trans
    (image_mono (tsupport_fiberEnergyDensity_subset χ n))

theorem hasCompactSupport_fiberEnergy [T2Space Y] (hc : HasCompactSupport χ) (n : ℕ) :
    HasCompactSupport (fiberEnergy χ n) :=
  (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fiberEnergy_subset hc n)

end Support

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The squared real dual norm is smooth even where the fiber derivative vanishes. -/
theorem contDiff_fiberEnergyDensity (reg : ContDiff ℝ ∞ χ) (n : ℕ) :
    ContDiff ℝ ∞ (fiberEnergyDensity χ n) := by
  let D (p : Y × ℂ) := fderiv ℝ (fun w => χ (p.1,w)) p.2
  have d : ContDiff ℝ ∞ D := by
    refine ContDiff.fderiv (m := ∞) (f := fun p : Y × ℂ => fun w => χ (p.1,w))
      ?_ contDiff_snd (by simp)
    exact reg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have sq (p : Y × ℂ) : ‖D p‖ ^ 2 = D p 1 ^ 2 + D p Complex.I ^ 2 := by
    simpa [Fin.sum_univ_two] using Complex.orthonormalBasisOneI.norm_dual (D p)
  change ContDiff ℝ ∞ (fun p => χ p ^ (n-2) * ‖D p‖ ^ 2)
  simp_rw [sq]
  exact (reg.pow _).mul (((d.clm_apply contDiff_const).pow 2).add
    ((d.clm_apply contDiff_const).pow 2))

theorem contDiff_fiberEnergy (reg : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) :
    ContDiff ℝ ∞ (fiberEnergy χ n) :=
  contDiff_fiberIntegral volume (contDiff_fiberEnergyDensity reg n)
    (hasCompactSupport_fiberEnergyDensity hc n)

theorem isCompact_fiberEnergy_superlevel (reg : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : IsCompact {y | t ≤ fiberEnergy χ n y} := by
  apply (hasCompactSupport_fiberEnergy hc n).of_isClosed_subset
    (isClosed_le continuous_const (contDiff_fiberEnergy reg hc n).continuous)
  exact fun _ hy => subset_closure (ht.trans_le hy).ne'

end Kahler
