module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
import Kahler.Sobolev.MovingPoincare
import Kahler.ShrinkIntegral
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Gluing local mean square estimates

The center on a patch may depend on the test function. A positive measure
overlap bounds the cost of keeping one center on both patches. Connectedness
propagates a single choice of center, then compactness bounds the total cost.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

section Overlap
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem shift_integrable {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (a : ℝ) :
    Integrable (fun x => (f x - a)^2) μ :=
  ((hf.sub continuous_const).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Transfer the center from U to V. The cost depends on the overlap,
and the estimate remains valid at zero energy. -/
private theorem transfer_center {μ : Measure X} [IsProbabilityMeasure μ]
    {U V : Set X} (hm : 0 < μ.real (U ∩ V)) {f : X → ℝ} (hf : Continuous f)
    {a b A B e : ℝ}
    (hu : (∫ x in U, (f x - a)^2 ∂μ) ≤ A * e)
    (hv : (∫ x in V, (f x - b)^2 ∂μ) ≤ B * e) :
    (∫ x in V, (f x - a)^2 ∂μ) ≤ 2 * (B + 2 * (A + B) / μ.real (U ∩ V)) * e := by
  have ia := shift_integrable (μ := μ) hf a
  have ib := shift_integrable (μ := μ) hf b
  have iu : IntegrableOn (fun x => (f x - a)^2) (U ∩ V) μ := ia.integrableOn
  have iv : IntegrableOn (fun x => (f x - b)^2) (U ∩ V) μ := ib.integrableOn
  have su := (setIntegral_mono_set ia.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ (inter_subset_left (s := U) (t := V)))).trans hu
  have sv := (setIntegral_mono_set ib.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ (inter_subset_right (s := U) (t := V)))).trans hv
  have gap : (a - b)^2 ≤ 2 * (A + B) / μ.real (U ∩ V) * e := by
    have cmp := integral_mono (integrable_const ((a - b)^2)) ((iu.add iv).const_mul 2)
      (fun x => show (a - b)^2 ≤ 2 * ((f x - a)^2 + (f x - b)^2) by
        linarith only [sq_nonneg (2 * f x - a - b)])
    simp only [Pi.add_apply, setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_add iu iv] at cmp
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith only [cmp, su, sv]
  have iw : IntegrableOn (fun x => (f x - b)^2) V μ := ib.integrableOn
  have cmp := integral_mono ia.integrableOn ((iw.add (integrable_const ((a - b)^2))).const_mul 2)
    (fun x => show (f x - a)^2 ≤ 2 * ((f x - b)^2 + (a - b)^2) by
      linarith only [sq_nonneg (f x + a - 2 * b)])
  simp only [Pi.add_apply, integral_const_mul, integral_add iw (integrable_const _),
    setIntegral_const, smul_eq_mul] at cmp
  have mass : μ.real V * (a - b)^2 ≤ (a - b)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
  linarith only [cmp, hv, mass.trans gap]

end Overlap

/-- Local bounds with arbitrary centers imply one bound around the global
probability mean, uniformly over the class P. No normalization or scaling
property is required of E. -/
theorem global_centered_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (P : (X → ℝ) → Prop) (E : (X → ℝ) → ℝ)
    (localBound : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : X → ℝ, P f → Continuous f → ∃ c : ℝ,
        (∫ y in U, (f y - c)^2 ∂μ) ≤ C * (E f)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, P f → Continuous f →
      (∫ y, (f y - ∫ z, f z ∂μ)^2 ∂μ) ≤ C * (E f)^2 := by
  classical
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  obtain ⟨U₀, op₀, mem₀, C₀, nn₀, base⟩ := localBound o
  choose! c bound using base
  let S := {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : X → ℝ, P f → Continuous f → (∫ y in U, (f y - c f)^2 ∂μ) ≤ C * (E f)^2}
  have op : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨U, hU, hx, cap⟩
    exact Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => ⟨U, hU, hy, cap⟩
  have oc : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨V, hV, xv, B, hB, capV⟩ := localBound x
    refine Filter.mem_of_superset (hV.mem_nhds xv) fun y yv => ?_
    rintro ⟨U, hU, yu, A, hA, capU⟩
    have hm : 0 < μ.real (U ∩ V) :=
      ENNReal.toReal_pos ((hU.inter hV).measure_pos μ ⟨y, yu, yv⟩).ne' (measure_ne_top _ _)
    refine hx ⟨V, hV, xv, 2 * (B + 2 * (A + B) / μ.real (U ∩ V)), by positivity, ?_⟩
    intro f pf hf
    obtain ⟨b, hb⟩ := capV f pf hf
    exact transfer_center hm hf (capU f pf hf) hb
  have full : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp oc, op⟩
    ⟨o, U₀, op₀, mem₀, C₀, nn₀, bound⟩
  have every : ∀ x : X, x ∈ S := fun x => full.symm ▸ mem_univ x
  unfold S at every
  simp only [mem_ofPred_eq] at every
  choose U hU mem cap using every
  choose C nn est using cap
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
  have covers (x : X) : ∃ i : s, x ∈ U i.val := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  refine ⟨∑ i : s, C i, Finset.sum_nonneg (fun i _ => nn i), ?_⟩
  intro f pf hf
  have minimize : (∫ y, (f y - ∫ z, f z ∂μ)^2 ∂μ) ≤ (∫ y, (f y - c f)^2 ∂μ) := by
    rw [shifted_square hf, shifted_square hf]
    linarith only [sq_nonneg (c f - ∫ z, f z ∂μ)]
  refine minimize.trans ((integral_le_sum_restrict_of_cover (U := fun i : s => U i)
    covers (shift_integrable hf (c f)) (fun _ => sq_nonneg _)).trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => est i f pf hf

end Kahler
