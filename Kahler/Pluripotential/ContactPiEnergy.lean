module

public import Kahler.Pluripotential.ContactEnergy
public import Kahler.EnergyOneEnvelope
import Mathlib.Tactic.Ring

/-! # The continuous case of Di Nezza–Guedj–Lu, Corollary 2.2 at p = 1

Here the logarithmic estimate in the paper's units is a conclusion.
The chart formula for the flow can also be used directly, without
passing through the π convention or changing the exponent to an integer.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Real

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Invert the normalization of the top power and of ddᶜ simultaneously.
Uniqueness identifies the given product, even for a nonsmooth potential. -/
theorem AffineMA.of_piProduct (solve : b.AffineMA) (hb : b.Smooth)
    (hn : 0 < Fintype.card ι) (unit : (b.volume ν).real univ = 1)
    {v : M → ℝ} {μ : Measure M} (prod : b.unitWedge.IsPiProduct v μ) :
    let u := fun x => (π * b.unitScale)⁻¹ * v x
    b.ContinuousPSH u ∧ a.mongeAmpere ν b.metric u = μ := by
  intro u
  have h := (solve.piProduct_normalized_iff hb).mp prod
  have scaled : ∀ i y, y ∈ (a.e i).source →
      b.metric i y = ((b.unitScale⁻¹ : ℝ) : ℂ) • b.unitWedge.metric i y := by
    intro i y hy
    rw [unitWedge,b.rescale_metric _ i y hy,Complex.coe_smul,Complex.coe_smul,
      inv_smul_smul₀ b.unitScale_pos.ne']
  have eq : (fun x => b.unitScale⁻¹ * (v x / π) - 0) = u := by
    funext x
    simp only [u,sub_zero,mul_inv_rev,div_eq_mul_inv]
    ring
  have hu : b.ContinuousPSH u := eq ▸ h.psh.scale_sub_const (inv_pos.mpr b.unitScale_pos) scaled 0
  have target := solve.normalized_product hb hn unit hu 0
  have eq' : (fun x => b.unitScale * u x - 0) = fun x => v x / π := by
    rw [← eq]
    funext x
    simp only [sub_zero,mul_inv_cancel_left₀ b.unitScale_pos.ne']
  rw [eq'] at target
  exact ⟨hu,target.unique h⟩

/-- Convert the independently proved real-order estimate to the
original integer-order formula on continuous potentials. -/
theorem AffineMA.diNezzaGuedjLu (solve : b.AffineMA)
    (hb : b.Smooth) (unit : (b.volume ν).real univ = 1)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.volume ν) b.ContinuousPSH) :
    b.unitWedge.DiNezzaGuedjLu := by
  intro _ _ hn _ _
  let d := π * b.unitScale
  have hd : 0 < d := mul_pos pi_pos b.unitScale_pos
  obtain ⟨A,B,hA,hB,est⟩ := solve.log_exponential hn unit alpha d
  refine ⟨A / d,B,div_pos hA hd,hB,fun k hk v μ prod _ _ top => ?_⟩
  let u := fun x => d⁻¹ * v x
  have hu : b.ContinuousPSH u ∧ a.mongeAmpere ν b.metric u = μ :=
    solve.of_piProduct hb hn unit prod
  have hi := inv_pos.mpr hd
  have upper (x : M) : u x ≤ -d⁻¹ := by
    simpa only [u,mul_neg,mul_one] using
      mul_le_mul_of_nonneg_left (top.2 (mem_range_self x)) hi.le
  have h := est k (by exact_mod_cast hk) u hu.1 _ hi upper
  have expo : (fun x => Real.exp (-((k:ℝ)*d) * u x)) =
      fun x => Real.exp (-(k:ℝ) * v x) := by
    funext x
    rw [show u x = d⁻¹ * v x from rfl,neg_mul,mul_assoc,mul_inv_cancel_left₀ hd.ne',neg_mul]
  have energy : (∫ x, -u x ∂μ) = d⁻¹ * ∫ x, -v x ∂μ := by
    rw [← integral_const_mul]
    simp only [u,mul_neg]
  rw [hu.2, expo, energy] at h
  rw [unitWedge_volume hn unit]
  exact h.trans_eq (by rw [div_eq_mul_inv]; ring)

end Kahler.ComplexCover.Potential
