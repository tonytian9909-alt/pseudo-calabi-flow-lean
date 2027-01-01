module

public import LCMA.Solvability
public import LCMA.SmoothEstimates
import Kahler.CoverLengthTrace
import Mathlib.Tactic.NormNum

/-! # Regularity criteria starting with the source

A finite error at one scale implies energy duality. Thus the three
criteria for a given solution also test existence of a solution of the
requested regularity, once the moving mean vanishes. The constants come
from the very same mixed estimates as for a preassigned solution.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Topology
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "μ" => b.probability ν

/-- The unshifted solve and estimates on a fixed slice. -/
structure SourceEstimates (g : b.SameClass) (s : ModulusConstants) (Λ : ℝ)
    extends MixedEstimates w ν g s Λ where
  normalized : ∀ f : X → ℝ, (∃! y : H, ChartSolution ν g y f) ↔
    (∫ x, f x ∂g.val.probability ν) = 0 ∧ ∃ F, RepresentsSource w ν g f F
  unique_ae : ∀ {u v f : X → ℝ}, ChartSolution ν g u f → ChartSolution ν g v f → u =ᵐ[μ] v

/-- One choice of the exponents and constants for all admissible metrics,
before choosing the source or even its regularity class. -/
def UniformSourceEstimates (b : a.Potential) : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ → ∃ s : ModulusConstants,
    ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
        SourceEstimates w ν g s Λ

variable {w ν} {s : ModulusConstants} {Λ : ℝ} {u f : X → ℝ}

theorem UniformWeakEstimates.withSources (e : UniformWeakEstimates b w ν)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (project : ∀ g : b.SameClass, g.val.Smooth → SlicePoisson g E Y) :
    UniformSourceEstimates w ν b := by
  intro l Λ hl le
  obtain ⟨s, cap⟩ := e l Λ hl le
  obtain ⟨_, _, green⟩ := Potential.uniform_green w pi (logCap l Λ)
  refine ⟨s, fun g hg bounds => ?_⟩
  obtain ⟨_, rep⟩ := g.property
  have solve := slicePoisson_tests w ν (project g hg)
  obtain ⟨_, hG, _⟩ := green _ _ rep solve fun x =>
    abs_le_logCap hl (bounds x).1 (bounds x).2
  exact ⟨cap g hg bounds, fun _ => normalized_solvable_iff w ν (project g hg) hG,
    fun hu hv => hu.unique_ae w ν solve hv⟩

include w in
/-- The trace need only be bounded on this one compact slice. -/
theorem memLp_two_of_trace_le {r : X → ℝ} {K : ℝ} (meas : AEMeasurable f μ) (mem : MemLp r 2 μ)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|) :
    MemLp f 2 μ := by
  have mt : MemLp (fun x => K * Wedge.trace (b.frame g.val x).w) 2 μ :=
    (continuous_const.mul (b.continuous_trace_frame g.val)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound := size
  rw [← b.energy_volume w ν g, MovingSlice.ae_volume_iff] at bound
  apply (mt.add mem.norm).mono' meas.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, Pi.add_apply] using bound

namespace SourceEstimates

variable (e : SourceEstimates w ν g s Λ)
include e

theorem unique_continuous {v z : C(X, ℝ)} (hv : ChartSolution ν g v f)
    (hz : ChartSolution ν g z f) : v = z :=
  DFunLike.coe_injective (Measure.eq_of_ae_eq (e.unique_ae hv hz) v.continuous z.continuous)

/-- Existence needs only the natural compatibility in moving volume.
The product by ρ is in background L² by compactness on this slice. -/
theorem solve_L2 (mem : MemLp f 2 μ) (mean : (∫ x, f x ∂g.val.probability ν) = 0) :
    ∃! y : Lp ℝ 2 μ, ChartSolution ν g y f := by
  have density : MemLp (fun x => Real.exp (b.ratio g.val x)) ∞ μ :=
    (b.continuous_ratio g.val).rexp.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have prod : MemLp (fun x => Real.exp (b.ratio g.val x) * f x) 2 μ := density.mul mem
  have int : Integrable f (g.val.probability ν) := by
    rw [← b.energy_volume w ν g, MovingSlice.integrable_volume_iff]
    exact prod.integrable (by norm_num)
  exact (e.normalized f).mpr ⟨mean, dual_of_weighted_L2 w ν int prod.neg⟩

/-- Lift any estimate phrased in terms of a representative to the
unique continuous solution. -/
theorem solve_continuous {P : C(X, ℝ) → Prop}
    (mem : MemLp f 2 μ) (mean : (∫ x, f x ∂g.val.probability ν) = 0)
    (estimate : ∀ {u : X → ℝ}, ChartSolution ν g u f →
      ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ P v) :
    ∃ v : C(X,ℝ), ChartSolution ν g v f ∧
      (∀ z : C(X,ℝ), ChartSolution ν g z f → z = v) ∧ P v := by
  obtain ⟨_,sol,_⟩ := e.solve_L2 mem mean
  obtain ⟨v,ae,hv⟩ := estimate sol
  have hv' := sol.congr_ae w ν ae.symm
  exact ⟨v,hv',fun _ hz => e.unique_continuous hz hv',hv⟩

variable (mean : (∫ x, f x ∂g.val.probability ν) = 0)
include mean

/-- One scale is enough to recover a weak solution. -/
theorem solve_of_finite_error {t : ℝ} (ht : 0 < t) (finite : sourceError w ν g f t < ∞) :
    ∃! y : H, ChartSolution ν g y f :=
  (e.normalized f).mpr ⟨mean, dual_of_finite_error w ν ht finite⟩

theorem bounded_iff :
    (∃! y : H, ChartSolution ν g y f ∧ eLpNorm (⇑y) ∞ μ < ∞) ↔ sourceError w ν g f 1 < ∞ := by
  constructor
  · rintro ⟨_, ⟨h, cap⟩, _⟩
    exact (e.solution h).criterion.1.mp cap
  · intro finite
    obtain ⟨y, h, uniq⟩ := e.solve_of_finite_error mean one_pos finite
    exact ⟨y, ⟨h, (e.solution h).criterion.1.mpr finite⟩, fun z hz => uniq z hz.1⟩

theorem continuous_iff :
    (∃! v : C(X, ℝ), ChartSolution ν g v f) ↔
      Tendsto (sourceError w ν g f) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨v, h, _⟩
    exact (e.solution h).criterion.2.1.mp ⟨v, EventuallyEq.rfl⟩
  · intro lim
    obtain ⟨t, ht, fin⟩ := (eventually_mem_nhdsWithin.and
      (lim.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ∞)))).exists
    obtain ⟨_, h, _⟩ := e.solve_of_finite_error mean ht fin
    obtain ⟨v, hv⟩ := (e.solution h).criterion.2.1.mpr lim
    have sol := h.congr_ae w ν hv.symm
    exact ⟨v, sol, fun _ hz => e.unique_continuous hz sol⟩

theorem holder_iff :
    (∃! v : C(X, ℝ), ChartSolution ν g v f ∧
      ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
      ∃ σ A : ℝ, 0 < σ ∧ 0 ≤ A ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, sourceError w ν g f t ≤ ENNReal.ofReal (A * t ^ σ) := by
  constructor
  · rintro ⟨v, ⟨h, cap⟩, _⟩
    exact (e.solution h).criterion.2.2.mp ⟨v, EventuallyEq.rfl, cap⟩
  · rintro ⟨σ, A, hs, hn, rate⟩
    obtain ⟨t, ht, le⟩ := (eventually_mem_nhdsWithin.and rate).exists
    obtain ⟨_, h, _⟩ := e.solve_of_finite_error mean ht (le.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨v, hv, cap⟩ := (e.solution h).criterion.2.2.mpr ⟨σ, A, hs, hn, rate⟩
    have sol := h.congr_ae w ν hv.symm
    exact ⟨v, ⟨sol, cap⟩, fun _ hz => e.unique_continuous hz.1 sol⟩

end SourceEstimates
end LCMA
