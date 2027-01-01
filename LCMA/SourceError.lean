module

public import LCMA.WeakComparison
public import LCMA.SobolevDual
public import LCMA.Characterization
public import Kahler.LaplacianTests

/-! # The error profile defined from the source alone

The shifted equation with source −ρ f has at most one energy
solution. Its definition uses neither a Poisson solver nor a choice of
potential u. For a normalized chart solution the resulting profile is
the error profile used in the uniform estimates.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)
local notation "j" => EnergyCore.inclusion (core)

/-- Definition 1.1 with the equation in transposition, on actual functions.
The source mean follows by testing against 1. -/
structure ChartSolution (g : b.SameClass) (u f : X → ℝ) : Prop where
  sobolev : a.ChartW12 ν u
  centered : (∫ x, u x ∂b.probability ν) = 0
  integrable : Integrable f (g.val.probability ν)
  equation : ∀ ξ : a.Test, (∫ x, u x * g.val.laplacian ξ.val x ∂g.val.probability ν) =
    ∫ x, ξ.val x * f x ∂g.val.probability ν

variable {u f : X → ℝ}

/-- In the distributional formulation it suffices to test against smooth
scalars. The chart Sobolev condition supplies integrability in moving
volume without assuming a uniform bound on its density. -/
theorem chartSolution_iff_smooth :
    ChartSolution ν g u f ↔ a.ChartW12 ν u ∧ (∫ x, u x ∂b.probability ν) = 0 ∧
      Integrable f (g.val.probability ν) ∧
      ∀ ξ : X → ℝ, a.SmoothScalar ξ →
        (∫ x, u x * g.val.laplacian ξ x ∂g.val.probability ν) =
          ∫ x, ξ x * f x ∂g.val.probability ν := by
  have hu (h : a.ChartW12 ν u) : Integrable u (g.val.probability ν) :=
    (g.val.memLp_of_chartW12 ν h).integrable (by norm_num)
  constructor
  · intro h
    exact ⟨h.sobolev, h.centered, h.integrable,
      (g.val.laplacian_test_iff_smooth (hu h.sobolev) h.integrable).mp h.equation⟩
  · rintro ⟨h,zero,hf,eq⟩
    exact ⟨h,zero,hf,(g.val.laplacian_test_iff_smooth (hu h) hf).mpr eq⟩

def ChartSolution.data (h : ChartSolution ν g u f) : Lp ℝ 2 (b.probability ν) :=
  (b.memLp_of_chartW12 ν h.sobolev).toLp u

include w in
/-- The strictly positive volume ratio gives the same null sets,
even without any uniform bound on its inverse. -/
theorem ChartSolution.source_measurable (h : ChartSolution ν g u f) :
    AEMeasurable f (b.probability ν) := by
  have hmov := h.integrable.aemeasurable
  rw [← b.energy_volume w ν g] at hmov
  exact ⟨_,hmov.measurable_mk,(MovingSlice.ae_volume_iff _).mp hmov.ae_eq_mk⟩

theorem ChartSolution.data_ae (h : ChartSolution ν g u f) :
    h.data ν =ᵐ[b.probability ν] u := (b.memLp_of_chartW12 ν h.sobolev).coeFn_toLp

theorem ChartSolution.data_centered (h : ChartSolution ν g u f) :
    (∫ x, h.data ν x ∂b.probability ν) = 0 :=
  (integral_congr_ae (h.data_ae ν)).trans h.centered

theorem ChartSolution.data_chartW12 (h : ChartSolution ν g u f) :
    a.ChartW12 ν (h.data ν) :=
  b.chartW12_congr ν h.sobolev (h.data_ae ν).symm

include w in
theorem ChartSolution.tested (h : ChartSolution ν g u f) :
    TestedLaplacian ν g (h.data ν) f := by
  have ae : h.data ν =ᵐ[g.val.probability ν] u := by
    rw [← b.energy_volume w ν g]
    exact (b.energyFamily w ν g).ae_volume_iff.mpr (h.data_ae ν)
  refine ⟨h.integrable,fun ξ => Eq.trans ?_ (h.equation ξ)⟩
  exact integral_congr_ae (ae.mono fun x e => congrArg (· * _) e)

/-- The right side is evaluated on the dense test core only. -/
def SolvesShiftedSource (g : b.SameClass) (f : X → ℝ) (t : ℝ)
    (z : (b.dirichletCore w ν g).Space) : Prop :=
  Integrable f (g.val.probability ν) ∧
    ∀ ξ : a.Test, shiftedEnergy (b.dirichletCore w ν g).inclusion t⁻¹ z
      ((b.dirichletCore w ν g).ofTest ξ) = -(∫ x, ξ.val x * f x ∂g.val.probability ν)

/-- For positive t the infimum is over a singleton for every weak
solution. An empty solution set has value ∞. -/
def sourceError (g : b.SameClass) (f : X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then
    ⨅ z : (b.dirichletCore w ν g).Space, ⨅ _ : SolvesShiftedSource w ν g f t z,
      eLpNorm (⇑((b.dirichletCore w ν g).inclusion z)) ∞ (b.probability ν)
  else 0

variable (ht : 0 < t)

include ht in
theorem SolvesShiftedSource.unique {z y : V}
    (hz : SolvesShiftedSource w ν g f t z) (hy : SolvesShiftedSource w ν g f t y) :
    z = y := by
  have eq : ∀ v, shiftedEnergy j t⁻¹ y v = shiftedEnergy j t⁻¹ z v :=
    isClosed_property (core).denseRange_ofTest
      (isClosed_eq (shiftedEnergy j t⁻¹ y).continuous (shiftedEnergy j t⁻¹ z).continuous)
      (fun ξ => (hy.2 ξ).trans (hz.2 ξ).symm)
  exact (existsUnique_shiftedEnergy j (core).inclusion_norm (inv_pos.mpr ht)
    (shiftedEnergy j t⁻¹ z)).unique (fun _ => rfl) eq

include ht in
theorem SolvesShiftedSource.error {z : V} (hz : SolvesShiftedSource w ν g f t z) :
    sourceError w ν g f t = eLpNorm (⇑(j z)) ∞ (b.probability ν) := by
  rw [sourceError, ite_eq_left ht]
  exact le_antisymm (iInf_le_of_le z (iInf_le _ hz))
    (le_iInf fun y => le_iInf fun hy => by rw [hz.unique w ν ht hy])

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y)

include p ht in
theorem ChartSolution.shifted (h : ChartSolution ν g u f) :
    ∃! z : V, SolvesShiftedSource w ν g f t z ∧
      j z = h.data ν - l2Resolvent w ν p ht (h.data ν) := by
  obtain ⟨v,⟨_,eq,⟨z,⟨sol,hz,_⟩,_⟩⟩,_⟩ :=
    (h.tested w ν).weakResolvent w ν p ht (h.data_chartW12 ν)
  have test : SolvesShiftedSource w ν g f t z :=
    ⟨h.integrable,fun ξ => (sol _).trans (eq.2 ξ)⟩
  exact ⟨z,⟨test,hz⟩,fun y hy => hy.1.unique w ν ht test⟩

include p in
theorem ChartSolution.sourceError_eq (h : ChartSolution ν g u f) :
    sourceError w ν g f = errorProfile w ν p (h.data ν) := by
  funext s
  by_cases hs : 0 < s
  · obtain ⟨z,⟨sol,eq⟩,_⟩ := h.shifted w ν hs p
    rw [sol.error w ν hs, eq, errorProfile_eq w ν p hs]
    rfl
  · simp [sourceError,errorProfile,hs]

include p ht in
/-- A larger f gives a smaller error solution, since H = −ρ f. -/
theorem SolvesShiftedSource.antitone {h : X → ℝ} {z y : V}
    (hz : SolvesShiftedSource w ν g f t z) (hy : SolvesShiftedSource w ν g h t y)
    (le : f ≤ᵐ[g.val.probability ν] h) : j y ≤ j z := by
  apply shiftedEnergy_le_of_tests w ν p ht
  intro ξ pos
  rw [hz.2,hy.2]
  have ct := a.continuous_val ξ
  obtain ⟨C,cap⟩ := (HasCompactSupport.of_compactSpace ξ.val).exists_bound_of_continuous ct
  have bd := ae_of_all (g.val.probability ν) cap
  exact neg_le_neg (integral_mono_ae
    (hz.1.bdd_mul ct.aestronglyMeasurable bd) (hy.1.bdd_mul ct.aestronglyMeasurable bd)
    (le.mono fun x hx => mul_le_mul_of_nonneg_left hx (pos x)))

include p in
theorem ChartSolution.source_dual (h : ChartSolution ν g u f) :
    ∃! F, RepresentsSource w ν g f F :=
  ((h.tested w ν).chartW12_iff_dual w ν p).mp (h.data_chartW12 ν)

theorem ChartSolution.representative (h : ChartSolution ν g u f) (v : C(X, ℝ)) :
    ContinuousMap.toLp 2 (b.probability ν) ℝ v = h.data ν ↔
      ⇑v =ᵐ[b.probability ν] u := by
  have e := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v
  constructor
  · intro eq
    rw [eq] at e
    exact e.symm.trans (h.data_ae ν)
  · intro ae
    exact Lp.ext (e.trans (ae.trans (h.data_ae ν).symm))

include p in
/-- (1.5c) stated for actual functions and the source-only error.
The norm comparison between metrics does not affect the constant. -/
theorem ChartSolution.holder_of_power (h : ChartSolution ν g u f)
    {α D A σ : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    (hn : 0 ≤ A) (hs : 0 < σ)
    (err : ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (A * t ^ σ)) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ (∀ x, |v x| ≤ A + D * A) ∧
      HolderBound (α * σ) (2 * (A + D * A)) v := by
  simp_rw [← h.representative ν]
  apply holder_of_error w ν p ha smooth.nonneg smooth (h.data_centered ν) hn hs
  intro s pos le
  rw [← errorProfile_eq w ν p pos, ← h.sourceError_eq w ν p]
  exact err s pos le

end LCMA
