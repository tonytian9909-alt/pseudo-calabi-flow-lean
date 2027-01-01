module

public import Kahler.MongeAmpere.MongeAmpere
public import Kahler.Pluripotential.ContactUnits
import Kahler.TestForm
import Mathlib.Tactic.Choose

/-! # Scaling a continuous Monge–Ampère measure

The new local primitives only have to represent the scaled background
form. Scaling all approximants then scales their volumes in complex
dimension n by cⁿ, in the same Haar units as before.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}

section Metric
variable [TopologicalSpace M] {a : ComplexCover ι κ M} {b k v : a.Potential} {φ : M → ℝ}

theorem Represents.scale_metric (h : b.Represents v φ) (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    ∃ u, k.Represents u (fun x => c * φ x) ∧
      ∀ i y, y ∈ (a.e i).source → u.metric i y = (c : ℂ) • v.metric i y := by
  have matrix (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
      k.metric i y + a.hessian (fun x => c * φ x) i y = (c : ℂ) • v.metric i y := by
    rw [eq i y hy]
    simpa only [testForm,sub_zero,h.gram hy,add_sub_cancel] using!
      h.twice.testForm_affine b.metric c 0 hy
  have adm : k.admissible (fun x => c * φ x) := by
    refine k.admissible_iff.mpr ⟨fun i => contDiffOn_const.mul (h.smooth i),?_⟩
    intro i y hy
    rw [matrix i y hy,Complex.coe_smul]
    exact (v.positive i y hy).smul hc
  obtain ⟨u,rep⟩ := adm
  refine ⟨u,rep,fun i y hy => ?_⟩
  rw [← matrix i y hy,hessian,rep.gram hy,add_sub_cancel]

end Metric

variable [Fintype κ] [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b k v : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {f : M → ℝ} {μ : Measure M}

theorem Represents.scale_volume (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (h : b.Represents v f) (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    ∃ u, k.Represents u (fun x => c * f x) ∧
      u.volume ν = ENNReal.ofReal (c ^ Fintype.card ι) • v.volume ν := by
  obtain ⟨u,rep,m⟩ := h.scale_metric hc eq
  refine ⟨u,rep,?_⟩
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  rw [v.volume_eq_scaled_formVolume ν u hc.le m,
    ← v.volume_eq_inVolumeUnits_formVolume ν v (fun _ _ _ => rfl)]

theorem IsMALimit.scale (h : b.IsMALimit ν f μ) (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.IsMALimit ν (fun x => c * f x) (ENNReal.ofReal (c ^ Fintype.card ι) • μ) := by
  let := h.finite
  obtain ⟨v,ψ,rep,lim,weak⟩ := h.witness
  choose u r vol using fun n => (rep n).scale_volume ν hc eq
  refine ⟨μ.smul_finite ENNReal.ofReal_ne_top,u,fun n x => c * ψ n x,r,?_,fun g => ?_⟩
  · exact Real.uniformContinuous_const_mul.comp_tendstoUniformly lim
  · simp only [vol,integral_smul_measure,smul_eq_mul]
    exact (weak g).const_mul _

end Kahler.ComplexCover.Potential
