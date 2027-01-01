module

public import Kahler.Dbar.DbarVector
public import Kahler.LocalBiholomorphism
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.NormNum

/-! # Vector transition laws under local L² convergence

A continuous vector limit respects the same differential on each
chart overlap. Subsequence extraction is local to a single overlap.
The inverse chart sends the exceptional set back to a null set, so no
uniform upper or lower bounds on the Jacobian are needed.
-/
@[expose] public section
namespace Kahler
open Filter MeasureTheory Metric Set Topology

section Measure
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  {F : ℕ → X → E} {g : X → E}

/-- Chebyshev's inequality for a sequence with vanishing squared error. -/
theorem inMeasure_of_integral_sq
    (int : ∀ n, Integrable (fun x => ‖F n x - g x‖^2) μ)
    (lim : Tendsto (fun n => ∫ x, ‖F n x - g x‖^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ F atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have cap := ENNReal.tendsto_ofReal (lim.div_const (ε^2))
  rw [zero_div, ENNReal.ofReal_zero] at cap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cap
    (fun _ => bot_le) ?_
  intro n
  have m := ((int n).div_const (ε^2)).measure_le_integral
    (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (sq_nonneg _))
    (s := {x | ε ≤ ‖F n x - g x‖}) fun x hx =>
      (one_le_div (pow_pos hε _)).mpr (pow_le_pow_left₀ hε.le hx 2)
  rwa [integral_div] at m

end Measure

namespace LocalBiholomorphism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {z : E} {f : E → E}
  (c : LocalBiholomorphism f z) {K : Set E}
include c

/-- Transfer an a.e. statement from the image of a compact set. -/
theorem ae_on_image (hk : IsCompact K) (sub : K ⊆ c.chart.source)
    {p : E → Prop} (h : ∀ᵐ y ∂ν.restrict (f '' K), p y) :
    ∀ᵐ x ∂ν.restrict K, p (f x) := by
  have diff : DifferentiableOn ℝ c.chart.symm c.chart.target :=
    (c.inverse.differentiableOn (by norm_num)).restrictScalars ℝ
  have free := ae_imp_of_ae_restrict h
  rw [ae_iff] at free
  have cut : {y | ¬(y ∈ f '' K → p y)} ⊆ c.chart.target := by
    intro y hy
    have mem : y ∈ f '' K := Classical.byContradiction fun hn => hy fun ht => (hn ht).elim
    obtain ⟨x,hx,rfl⟩ := mem
    simpa only [c.map_eq] using c.chart.map_source (sub hx)
  have zero := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero ν
    (diff.mono cut) free
  rw [ae_restrict_iff' hk.measurableSet, ae_iff]
  apply measure_mono_null _ zero
  intro x hx
  have mem : x ∈ K := Classical.byContradiction fun hn => hx fun ht => (hn ht).elim
  exact ⟨f x, fun h => hx fun h' => h ⟨x,h',rfl⟩, c.left (sub mem)⟩

variable {U V : Set E}

/-- A continuous transformation law on an overlap passes through
strong local L² convergence. In particular this applies to scalars,
real structures and vector fields. -/
theorem transfer_limit_at {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {A : ℕ → E → F} {B : ℕ → E → G} {u : E → F} {v : E → G} (T : E → F → G)
    (reg : ∀ x ∈ c.chart.source, ContinuousAt (Function.uncurry T) (x, u x))
    (hu : U ∈ 𝓝 z) (hv : V ∈ 𝓝 (f z))
    (cu : ContinuousOn u U) (cv : ContinuousOn v V)
    (ca : ∀ n, ContinuousOn (A n) U) (cb : ∀ n, ContinuousOn (B n) V)
    (coh : ∀ᶠ x in 𝓝 z, ∀ n, T x (A n x) = B n (f x))
    (leftLim : ∀ S ⊆ U, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖A n x - u x‖^2 ∂ν) atTop (𝓝 0))
    (rightLim : ∀ S ⊆ V, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖B n x - v x‖^2 ∂ν) atTop (𝓝 0)) :
    T z (u z) = v (f z) := by
  let := FiniteDimensional.proper ℝ E
  have here : ∀ᶠ x in 𝓝 z, x ∈ c.chart.source ∧ x ∈ U ∧ f x ∈ V ∧
      ∀ n, T x (A n x) = B n (f x) := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem,hu,c.smooth_at.continuousAt hv,coh]
      with x hx ux vx e using ⟨hx,ux,vx,e⟩
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp here
  let L := closedBall z r
  have src : L ⊆ c.chart.source := fun _ h => (sub h).1
  have inU : L ⊆ U := fun _ h => (sub h).2.1
  have inV : MapsTo f L V := fun _ h => (sub h).2.2.1
  have cf : ContinuousOn f L := c.smooth.continuousOn.mono src
  have kl : IsCompact L := isCompact_closedBall z r
  have kr := kl.image_of_continuousOn cf
  obtain ⟨φ,mono,leftAE⟩ := (inMeasure_of_integral_sq (F := A) (g := u)
    (fun n => ((((ca n).sub cu).norm.pow 2).mono inU).integrableOn_compact kl)
    (leftLim L inU kl)).exists_seq_tendsto_ae
  obtain ⟨ψ,inc,rightAE⟩ := (inMeasure_of_integral_sq (F := B ∘ φ) (g := v)
    (fun n => ((((cb (φ n)).sub cv).norm.pow 2).mono inV.image_subset).integrableOn_compact kr)
    ((rightLim _ inV.image_subset kr).comp mono.tendsto_atTop)).exists_seq_tendsto_ae
  have agree : (fun x => T x (u x)) =ᵐ[ν.restrict L] (v ∘ f) := by
    filter_upwards [ae_restrict_mem kl.measurableSet,leftAE,c.ae_on_image kl src rightAE]
      with x hx left right
    have pushed : Tendsto (fun n => T x (A (φ (ψ n)) x)) atTop (𝓝 (T x (u x))) :=
      (reg x (src hx)).tendsto.comp (tendsto_const_nhds.prodMk_nhds (left.comp inc.tendsto_atTop))
    exact tendsto_nhds_unique (pushed.congr fun n => (sub hx).2.2.2 (φ (ψ n))) right
  have comp : ContinuousOn (fun x => T x (u x)) L := fun x hx =>
    (reg x (src hx)).comp_continuousWithinAt (f := fun y => (y, u y)) (continuousWithinAt_id.prodMk
      ((cu.mono inU) x hx))
  have eq := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset agree) isOpen_interior
    (comp.mono interior_subset)
    ((cv.comp cf inV).mono interior_subset)
  exact eq (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds z hr))

variable {A B : ℕ → E → E} {u v : E → E}

/-- A vector identity on a neighborhood transfers to the limiting
fields at the center. The chart source can be shrunk as needed. -/
theorem vector_limit_at (hu : U ∈ 𝓝 z) (hv : V ∈ 𝓝 (f z))
    (cu : ContinuousOn u U) (cv : ContinuousOn v V)
    (ca : ∀ n, ContinuousOn (A n) U) (cb : ∀ n, ContinuousOn (B n) V)
    (coh : ∀ᶠ x in 𝓝 z, ∀ n, fderiv ℂ f x (A n x) = B n (f x))
    (leftLim : ∀ S ⊆ U, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖A n x - u x‖^2 ∂ν) atTop (𝓝 0))
    (rightLim : ∀ S ⊆ V, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖B n x - v x‖^2 ∂ν) atTop (𝓝 0)) :
    fderiv ℂ f z (u z) = v (f z) := by
  refine c.transfer_limit_at (fun x v => fderiv ℂ f x v) ?_ hu hv cu cv ca cb coh leftLim rightLim
  intro x hx
  have d : ContinuousAt (fderiv ℂ f) x :=
    ((c.smooth.contDiffAt (c.chart.open_source.mem_nhds hx)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  exact (d.comp continuousAt_fst).clm_apply continuousAt_snd

end LocalBiholomorphism
end Kahler
