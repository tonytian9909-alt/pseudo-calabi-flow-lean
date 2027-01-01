module

public import Kahler.W22Weak
public import Kahler.WeakSecondUnique
import Kahler.DirichletRestriction
import Kahler.CoverPartition

/-! # Local representatives of the second derivative in the W²,² completion

Within a single chart, the second derivative agrees with any prescribed
weak representatives and does not depend on the subdomain used to take
the completion. All comparisons are for the entire bilinear form.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

section Restrict
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} {U D : Set E} {G : E → E →L[ℝ] ℝ}

/-- A test and its differential vanish outside the smaller region. -/
theorem HasWeakDirectionalOn.mono {f g : E → ℝ} {v : E}
    (h : HasWeakDirectionalOn ν D f g v) (inc : U ⊆ D) :
    HasWeakDirectionalOn ν U f g v := by
  intro ψ sm c sub
  have eq {φ : E → ℝ} (off : ∀ x ∉ U, φ x = 0) :
      (∫ x in U, φ x ∂ν) = ∫ x in D, φ x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν.restrict D) off,
      Measure.restrict_restrict_of_subset inc]
  refine (eq ?_).trans ((h ψ sm c (sub.trans inc)).trans (congrArg Neg.neg (eq ?_).symm))
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)]
    simp

theorem HasWeakDifferentialOn.mono {f : E → ℝ}
    (h : HasWeakDifferentialOn ν D f G) (inc : U ⊆ D) :
    HasWeakDifferentialOn ν U f G :=
  fun v => (h v).mono inc

theorem HasWeakSecondOn.mono {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : HasWeakSecondOn ν D G B) (inc : U ⊆ D) : HasWeakSecondOn ν U G B :=
  fun v => (h v).mono inc

end Restrict

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (i : κ) {U D : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)

/-- The global L² value fixes the first differential, hence also its
weak derivative, independently of the choice of representatives. -/
theorem chartSecond_unique (u : b.W22 ν) {f : X → ℝ}
    (hf : b.w22ToL2 ν u =ᵐ[b.probability ν] f)
    {G : W → W →L[ℝ] ℝ} (mg : MemLp G 2 (ν.restrict U))
    (weak : HasWeakDifferentialOn ν U (f ∘ a.e i) G)
    {B : W → W →L[ℝ] W →L[ℝ] ℝ} (mb : MemLp B 2 (ν.restrict U))
    (sec : HasWeakSecondOn ν U G B) :
    b.chartSecond ν i op hd sub u =ᵐ[ν.restrict U] B := by
  let w := a.cutoffs
  have first := b.chartDifferential_unique w ν b.origin i op hd sub (b.w22ToEnergy w ν u)
    (by rw [b.inclusion_w22ToEnergy]; exact hf) mg weak
  exact ((b.weak_chartSecond w ν i op hd sub u).congr first Filter.EventuallyEq.rfl).ae_eq
    op sec (Lp.memLp _) mb

variable (openD : IsOpen D) (compact : IsCompact (closure D)) (inside : closure D ⊆ (a.e i).source)

theorem chartSecond_restrict (inc : U ⊆ D) (u : b.W22 ν) :
    b.chartSecond ν i op hd sub u =ᵐ[ν.restrict U]
      b.chartSecond ν i openD compact inside u := by
  let w := a.cutoffs
  have first := b.chartDifferential_restrict w ν b.origin i op hd sub openD compact inside
    inc (b.w22ToEnergy w ν u)
  have sec := (b.weak_chartSecond w ν i openD compact inside u).mono inc
  exact ((b.weak_chartSecond w ν i op hd sub u).congr first Filter.EventuallyEq.rfl).ae_eq
    op sec (Lp.memLp _) ((Lp.memLp _).mono_measure (Measure.restrict_mono inc le_rfl))

/-- The overlap is taken in the same chart, with no regularity condition
on the boundaries of the two subdomains. -/
theorem chartSecond_inter (u : b.W22 ν) :
    b.chartSecond ν i op hd sub u =ᵐ[ν.restrict (U ∩ D)]
      b.chartSecond ν i openD compact inside u := by
  have cl : closure (U ∩ D) ⊆ closure U := closure_mono inter_subset_left
  have hk := hd.of_isClosed_subset isClosed_closure cl
  have restrict {V : Set W} := b.chartSecond_restrict ν i (D := V) (op.inter openD) hk (cl.trans sub)
  exact (restrict op hd sub inter_subset_left u).symm.trans
    (restrict openD compact inside inter_subset_right u)

end ComplexCover.Potential
end Kahler
