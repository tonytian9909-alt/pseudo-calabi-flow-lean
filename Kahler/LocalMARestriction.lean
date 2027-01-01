module

public import Kahler.LocalMAIdentification
public import Kahler.BoundedPSH
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Locality of the Monge–Ampère measure on nested domains

Restriction of a bounded PSH function to an open subdomain preserves
its local decreasing-test characterization. The two operators may have
been chosen independently, and neither measure need have finite mass.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory Topology

section Inclusion
variable {E : Type*} {U D : Set E} {f : D → ℝ}

theorem extension_inclusion (sub : U ⊆ D) :
    EqOn (extension D f) (extension U (f ∘ inclusion sub)) U := by
  intro x hx
  rw [extension_of_mem (sub hx), extension_of_mem hx]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem psh.restrict (hf : psh D f) (sub : U ⊆ D) : psh U (f ∘ inclusion sub) := by
  refine ⟨hf.1.comp (continuous_inclusion sub), ?_⟩
  have h : CircleSubmeanOn U (extension D f) :=
    fun x v r hr inc => hf.2 x v r hr (fun z hz => sub (inc z hz))
  exact h.congr (extension_inclusion sub)

theorem boundedPSH.restrict (hf : boundedPSH D f) (sub : U ⊆ D) :
    boundedPSH U (f ∘ inclusion sub) := by
  obtain ⟨p,C,bd⟩ := hf
  exact ⟨p.restrict sub,C,fun x => bd (inclusion sub x)⟩

end Inclusion

section Measure
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {U D : Set E} {μ : Measure D}

/-- The inclusion drops the complement, where the test already vanishes. -/
theorem integral_comap_inclusion (op : IsOpen U) (sub : U ⊆ D) {b : E → ℝ}
    (supp : tsupport b ⊆ U) :
    (∫ x : U, b x ∂μ.comap (inclusion sub)) = ∫ x : D, b x ∂μ := by
  have emb := (IsOpenEmbedding.inclusion sub (op.preimage continuous_subtypeVal)).measurableEmbedding
  have eq := emb.integral_map (μ := μ.comap (inclusion sub)) (fun x : D => b x)
  rw [emb.map_comap, range_inclusion] at eq
  refine eq.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  exact fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (supp h))

end Measure

variable {m : ℕ} {U D : Set (Fin m → ℂ)}
  {MA : (D → ℝ) → Measure D} {M : (U → ℝ) → Measure U}
  {f : D → ℝ} {μ : Measure D}

theorem IsLocalMA.restrict (h : IsLocalMA f μ) (ou : IsOpen U) (sub : U ⊆ D) :
    IsLocalMA (f ∘ inclusion sub) (μ.comap (inclusion sub)) := by
  constructor
  · have emb := (IsOpenEmbedding.inclusion sub (ou.preimage continuous_subtypeVal)).measurableEmbedding
    refine ⟨fun x => ?_⟩
    obtain ⟨V,near,fin⟩ := h.locallyFinite.finiteAtNhds (inclusion sub x)
    refine ⟨_,(continuous_inclusion sub).continuousAt.preimage_mem_nhds near,?_⟩
    rw [emb.comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt fin
  intro V ov ck fit w sm p lim b reg supp
  have inc := (supp.trans subset_closure).trans fit
  rw [integral_comap_inclusion ou sub inc]
  refine h.weak _ ov ck (fit.trans sub) w sm p ?_ b reg supp
  intro x hx
  rw [extension_inclusion sub (f := f) (fit (subset_closure hx))]
  exact lim x hx

/-- A local operator agrees with every measure satisfying the same
weak-limit characterization on one bounded PSH test. -/
theorem LocalOperator.identify (ma : LocalOperator D MA) (op : IsOpen D)
    (hf : boundedPSH D f) (h : IsLocalMA f μ) : MA f = μ := by
  classical
  let MB := Function.update MA f μ
  have mb : LocalOperator D MB := by
    intro g p bd
    by_cases e : g = f
    · subst g
      simpa only [MB,Function.update_self] using h
    simpa only [MB,Function.update_of_ne e] using ma g p bd
  exact (ma.congr mb op hf.1 hf.2).trans (Function.update_self f μ MA)

/-- Both measures are taken on the actual domain subtypes. No
assumption about boundary mass or an extension outside D is needed. -/
theorem LocalOperator.restrict_eq (ma : LocalOperator D MA) (mu : LocalOperator U M)
    (ou : IsOpen U) (sub : U ⊆ D) (hf : boundedPSH D f) :
    M (f ∘ inclusion sub) = (MA f).comap (inclusion sub) :=
  mu.identify ou (hf.restrict sub) ((ma _ hf.1 hf.2).restrict ou sub)

/-- Test a set given in ambient coordinates, in particular the
closure of the next obstacle inside the open predecessor. -/
theorem LocalOperator.restrict_apply (ma : LocalOperator D MA) (mu : LocalOperator U M)
    (ou : IsOpen U) (sub : U ⊆ D) (hf : boundedPSH D f)
    {F : Set (Fin m → ℂ)} (inc : F ⊆ U) :
    M (f ∘ inclusion sub) (Subtype.val ⁻¹' F) = MA f (Subtype.val ⁻¹' F) := by
  have emb := (IsOpenEmbedding.inclusion sub (ou.preimage continuous_subtypeVal)).measurableEmbedding
  rw [ma.restrict_eq mu ou sub hf, emb.comap_apply]
  have eq : inclusion sub '' (Subtype.val ⁻¹' F) = Subtype.val ⁻¹' F := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x.val,inc hx⟩,hx,rfl⟩⟩
  rw [eq]

end Kahler.InverseCapacity
