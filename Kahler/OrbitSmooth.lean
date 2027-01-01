module

public import Kahler.TranslationSmooth
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Preserving smooth regions under localized averaging

An open region containing the compact orbit admits a common neighbourhood
of the base point for all parameters in the support. The output chart,
in contrast, is chosen separately at each point of the orbit.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {I κ X : Type*} [Fintype I] [TopologicalSpace X] {a : ComplexCover I κ X}
local notation "W" => (I → ℂ)

def SmoothAt (a : ComplexCover I κ X) (f : X → ℝ) (x : X) : Prop :=
  ∀ i z, z ∈ (a.e i).source → a.e i z = x → ContDiffAt ℝ ∞ (f ∘ a.e i) z

theorem smoothAt_of_chart {f : X → ℝ} {i : κ} {z : W} (hz : z ∈ (a.e i).source)
    (h : ContDiffAt ℝ ∞ (f ∘ a.e i) z) : a.SmoothAt f (a.e i z) := by
  intro j y hy e
  have hi : a.e j y ∈ (a.e i).target := e.symm ▸ (a.e i).map_source hz
  have eq : a.tr j i y = z := (congrArg (a.e i).symm e).trans ((a.e i).left_inv hz)
  have d : ContDiffAt ℝ ∞ (f ∘ a.e i) (a.tr j i y) := by rwa [eq]
  exact (d.comp y (tr_smooth hy hi)).congr_of_eventuallyEq
    ((a.tr_local hy hi).mono fun _ h => congrArg f h.symm)

theorem smoothAt_average {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] {σ : P → X → X}
    (ct : Continuous (Function.uncurry σ)) (sm : a.SmoothAction σ)
    {f : X → ℝ} {x : X} {k : Set P} (hk : IsCompact k) {U : Set X}
    (op : IsOpen U) (reg : ∀ y ∈ U, a.SmoothAt f y) (maps : ∀ b ∈ k, σ b x ∈ U)
    (μ : Measure P) [IsLocallyFiniteMeasure μ] {w : P → ℝ}
    (hw : ContDiff ℝ ∞ w) (sub : Function.support w ⊆ k) :
    a.SmoothAt (fun y => ∫ b, w b * f (σ b y) ∂μ) x := by
  rintro i z hz rfl
  let g (p : W × P) := σ p.2 (a.e i p.1)
  have cg (p : W × P) (h : p.1 ∈ (a.e i).source) : ContinuousAt g p :=
    ct.continuousAt.comp (f := fun q : W × P => (q.2,a.e i q.1))
      (continuousAt_snd.prodMk_nhds ((a.e i).continuousAt h |>.comp continuousAt_fst))
  let D := {p : W × P | p.1 ∈ (a.e i).source ∧ g p ∈ U}
  have od : IsOpen D := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (continuousAt_fst.preimage_mem_nhds ((a.e i).open_source.mem_nhds hp.1))
      ((cg p hp.1).preimage_mem_nhds (op.mem_nhds hp.2))
  have cover : ({z} : Set W) ×ˢ k ⊆ D := by
    rintro ⟨_,b⟩ ⟨(rfl : _ = z),hb⟩
    exact ⟨hz, maps b hb⟩
  obtain ⟨V,L,hv,_,mem,kl,fit⟩ := generalized_tube_lemma isCompact_singleton hk od cover
  let F (y : W) (b : P) := w b * f (g (y,b))
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry F) (V ×ˢ k) := by
    intro p hp
    obtain ⟨src, inside⟩ := fit (show p ∈ V ×ˢ L from ⟨hp.1,kl hp.2⟩)
    obtain ⟨j,hj⟩ := a.covers (g p)
    have df := reg (g p) inside j _ ((a.e j).map_target hj) ((a.e j).right_inv hj)
    have d : ContDiffAt ℝ ∞ (fun q => (a.e j).symm (g q)) p :=
      (sm p.2 i j p.1 src hj).comp (f := Prod.swap) p (contDiffAt_snd.prodMk contDiffAt_fst)
    have h : ContDiffAt ℝ ∞ (f ∘ g) p := by
      refine (df.comp p d).congr_of_eventuallyEq ?_
      filter_upwards [(cg p src).eventually ((a.e j).open_target.eventually_mem hj)] with q hq
      exact congrArg f ((a.e j).right_inv hq).symm
    exact ((hw.contDiffAt.comp p contDiffAt_snd).mul h).contDiffWithinAt
  have avg := ContDiffOn.parametric_integral (f := F) (μ := μ) hv hk Subset.rfl smooth
    hk.measure_lt_top.ne
  refine (avg.contDiffAt (hv.mem_nhds (mem (mem_singleton z)))).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun y => ?_
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := k) (f := F y)
    fun b hb => by
      have zero : w b = 0 := Function.notMem_support.mp (fun h => hb (sub h))
      simp only [F, zero, zero_mul]).symm

end Kahler.ComplexCover
