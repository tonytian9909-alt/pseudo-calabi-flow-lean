module

public import Kahler.Energy.CoverAubinDensity
public import Kahler.Energy.CoverAubinCocycle

/-! # Energy increments with a fixed reference volume

In a deformation of the Kähler class the volume of the class changes.
We use the initial reference mass even on shifted segments. The ratio
of total masses then multiplies all three sides of a triangle equally.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u v : a.Potential)

theorem exp_ratio_segment :
    ContinuousOn (Function.uncurry fun s x => Real.exp (b.ratio (u.segment v s) x))
      (Icc 0 1 ×ˢ univ) := by
  have c := a.time_continuousOn (φ := u.segmentDensity v)
    (fun i => (u.segmentDensity_chart v i).continuousOn)
  refine (c.mul ((b.continuous_ratio u).rexp.comp continuous_snd).continuousOn).congr ?_
  intro p _
  change Real.exp (b.ratio (u.segment v p.1) p.2) =
    Real.exp (u.ratio (u.segment v p.1) p.2) * Real.exp (b.ratio u p.2)
  rw [← Real.exp_add, ratio, ratio, ratio, ← Complex.add_re, sub_add_sub_cancel]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def fixedEnergy (b u v : a.Potential) (f : M → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ x, Real.exp (b.ratio (u.segment v s) x) * f x ∂b.probability ν

variable [CompactSpace M] [Nonempty M] {u v} {φ ψ : M → ℝ}

theorem fixedIntegral (u : a.Potential) (f : M → ℝ) :
    (∫ x, Real.exp (b.ratio u x) * f x ∂b.probability ν) =
      ((b.volume ν).real univ)⁻¹ * (u.volume ν).real univ *
        ∫ x, f x ∂u.probability ν := by
  let := u.volume_finite ν
  let := u.volume_open_pos ν
  have hp : (u.volume ν).real univ ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨isOpen_univ.measure_ne_zero _ univ_nonempty, measure_ne_top _ _⟩
  rw [probability, probability, integral_smul_measure, integral_smul_measure,
    ← integral_exp_density (b.continuous_ratio u), ← b.volume_ratio ν u,
    ENNReal.toReal_inv, ENNReal.toReal_inv, smul_eq_mul, smul_eq_mul, mul_assoc]
  change _ = _ * ((u.volume ν).real univ * (((u.volume ν).real univ)⁻¹ * _))
  rw [mul_inv_cancel_left₀ hp]
  rfl

include w

theorem Represents.fixedEnergy_eq (h : u.Represents v φ) (f : M → ℝ) :
    b.fixedEnergy ν u v f = ((b.volume ν).real univ)⁻¹ * (u.volume ν).real univ *
      u.aubinMabuchi ν v f := by
  rw [fixedEnergy, aubinMabuchi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  simpa only [segmentMean, (h.segment hs).mass_real w ν] using
    b.fixedIntegral ν (u.segment v s) f

theorem Represents.fixedEnergy_cocycle {z : a.Potential}
    (h : z.Represents u φ) (k : z.Represents v ψ) :
    b.fixedEnergy ν z v ψ - b.fixedEnergy ν z u φ = b.fixedEnergy ν u v (ψ - φ) := by
  rw [k.fixedEnergy_eq b w ν, h.fixedEnergy_eq b w ν, (h.diff k).fixedEnergy_eq b w ν,
    ← mul_sub, h.aubinMabuchi_cocycle w ν k, h.mass_real w ν]

theorem Represents.fixedEnergy_one (h : u.Represents v φ) :
    b.fixedEnergy ν v v 1 = b.fixedEnergy ν u u 1 := by
  have one (p : a.Potential) : p.aubinMabuchi ν p 1 = 1 := by
    simp [aubinMabuchi, segmentMean, integral_const, probReal_univ]
  rw [v.represents_self.fixedEnergy_eq b w ν, u.represents_self.fixedEnergy_eq b w ν,
    one, one, h.mass_real w ν]

end Kahler.ComplexCover.Potential
