module

public import Kahler.DirichletOfCharts
public import LCMA.WeakChart
import Mathlib.Tactic.Ring

/-! # From the chart Sobolev formulation to the LCMA error equation

Tian–Zheng, Definitions 1.1–1.3 and §5.2, Step 1. The slice Poisson
solver gives density of the unit shift. The energy and distributional
formulations then use the same representative. The equation for the
resolvent holds for every energy test, including constants.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)
local notation "j" => EnergyCore.inclusion (core)
local notation "R" => l2Resolvent w ν p ht

include p in
/-- Any function, with neither measurability nor an equation assumed. -/
theorem chartW12_iff_energy (u : X → ℝ) :
    a.ChartW12 ν u ↔ ∃! v : V, j v =ᵐ[b.probability ν] u :=
  b.chartW12_iff_energy w ν g (denseRange_shiftedL2 w ν p zero_lt_one) u

include p in
theorem TestedLaplacian.chartW12_iff_bound {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) :
    a.ChartW12 ν u ↔ ∃ C, 0 ≤ C ∧ EnergySourceBound w ν g f C :=
  (b.mem_energy_iff_chartW12 w ν g (denseRange_shiftedL2 w ν p zero_lt_one) u).symm.trans
    (h.energy_iff w ν p)

include p in
theorem TestedLaplacian.energyRepresentative {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) (hu : a.ChartW12 ν u) :
    ∃! v : V, j v = u ∧ VariationalLaplacian w ν v f := by
  obtain ⟨v,hv,uniq⟩ := (chartW12_iff_energy w ν p u).mp hu
  have e : j v = u := Lp.ext hv
  exact ⟨v,⟨e,(variationalLaplacian_iff w ν v f).mpr (e.symm ▸ h)⟩,
    fun z hz => uniq z (hz.1.symm ▸ Filter.EventuallyEq.rfl)⟩

/-- Equation (5.7). Subtract the error in the energy space before
taking representatives, so no pointwise derivative is used. -/
theorem variationalError_step {v z : V}
    (sol : ∀ ξ : V, shiftedEnergy j t⁻¹ z ξ = shiftedEnergy j 0 v ξ) (ξ : V) :
    shiftedEnergy j 0 (v - z) ξ =
      t⁻¹ * ∫ x, j z x * j ξ x ∂b.probability ν := by
  have pair : (∫ x, j z x * j ξ x ∂b.probability ν) = ⟪j z,j ξ⟫ := by
    rw [real_inner_comm, L2.inner_def]
    rfl
  rw [pair, map_sub]
  change shiftedEnergy j 0 v ξ - shiftedEnergy j 0 z ξ = _
  rw [← sol ξ, shiftedEnergy_apply, shiftedEnergy_apply]
  ring

/-- The error is centered even for unnormalized data. -/
theorem l2Resolvent_error_mean (u : H) :
    (∫ x, (u - R u : H) x ∂b.probability ν) = 0 := by
  rw [integral_congr_ae (Lp.coeFn_sub u (R u))]
  change (∫ x, u x - R u x ∂b.probability ν) = 0
  rw [integral_sub ((Lp.memLp u).integrable (by norm_num))
    ((Lp.memLp (R u)).integrable (by norm_num)), l2Resolvent_mean, sub_self]

/-- Definitions 1.1–1.3 and (5.7) with the normalization of u left
free. If u has zero mean, both terms of the decomposition have zero
mean. Only the C² tests pair directly with the integrable source. -/
theorem TestedLaplacian.weakResolvent {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) (hu : a.ChartW12 ν u) :
    ∃! v : V, j v = u ∧ VariationalLaplacian w ν v f ∧
      ∃! z : V, (∀ ξ : V, shiftedEnergy j t⁻¹ z ξ = shiftedEnergy j 0 v ξ) ∧
        j z = u - R u ∧ j (v - z) = R u ∧
        eLpNorm (⇑(j z)) ∞ (b.probability ν) = essentialError w ν p ht u ∧
        (∫ x, j z x ∂b.probability ν) = 0 ∧
        (∫ x, j (v - z) x ∂b.probability ν) = (∫ x, u x ∂b.probability ν) ∧
        ∀ ξ : V, shiftedEnergy j 0 (v - z) ξ =
          t⁻¹ * ∫ x, j z x * j ξ x ∂b.probability ν := by
  obtain ⟨v,⟨e,eq⟩,uniq⟩ := h.energyRepresentative w ν p hu
  refine ⟨v,⟨e,eq,?_⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  obtain ⟨z,⟨sol,hz,err⟩,_⟩ := variationalError w ν p ht v
  rw [e] at hz err
  have hy : j (v - z) = R u := by rw [map_sub, e, hz, sub_sub_cancel]
  exact ⟨z,⟨sol,hz,hy,err,by rw [hz,l2Resolvent_error_mean],
      by rw [hy,l2Resolvent_mean],variationalError_step w ν sol⟩,
    fun y h => (core).inclusion_injective (h.2.1.trans hz.symm)⟩

end LCMA
