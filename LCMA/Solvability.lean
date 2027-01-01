module

public import LCMA.Green
public import LCMA.SourceError
import Kahler.Heat.HeatLinearity
import Mathlib.Tactic.Ring

/-! # Solvability for integrable data in the energy dual

The compatibility condition is in moving volume, while the normalization
of the solution and the Green operator are in background volume. First
solve the coercive shifted problem. At unit shift, its solution z has
zero mean and the correction Gz removes the mass term. No L² assumption
on the original source is needed.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u v f : X → ℝ} {t : ℝ}

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "Z" => centeredL2 (b.probability ν)
local notation "core" => b.dirichletCore w ν g
local notation "j" => EnergyCore.inclusion (core)
local notation "bg" => b.dirichletCore w ν b.origin

include w in
/-- Pairing with the weighted source uses moving volume exactly once. -/
private theorem weighted_pairing (g : b.SameClass) (f : X → ℝ) (ξ : a.Test) :
    (∫ x, ξ.val x * -(Real.exp (b.ratio g.val x) * f x) ∂b.probability ν) =
      -(∫ x, ξ.val x * f x ∂g.val.probability ν) := by
  rw [← b.energy_volume w ν g, MovingSlice.integral_volume, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Potential.energyFamily]; ring)

/-- The dual condition is equivalent to solvability at any one positive
shift, even for a source of nonzero mean. -/
theorem shifted_iff_dual (ht : 0 < t) :
    (∃ z, SolvesShiftedSource w ν g f t z) ↔ ∃ F, RepresentsSource w ν g f F := by
  constructor
  · rintro ⟨z, hf, test⟩
    obtain ⟨e, he, _⟩ := b.dirichlet_dual_equiv w ν b.origin g
    refine ⟨e (shiftedEnergy j t⁻¹ z), hf, fun ξ => ?_⟩
    rw [he, test, weighted_pairing w ν]
  · rintro ⟨F, hf, test⟩
    obtain ⟨e, he, _⟩ := b.dirichlet_dual_equiv w ν g b.origin
    obtain ⟨z, hz, _⟩ := existsUnique_shiftedEnergy j (core).inclusion_norm (inv_pos.mpr ht) (e F)
    refine ⟨z, hf, fun ξ => ?_⟩
    rw [hz, he, test, weighted_pairing w ν]

/-- A finite source error excludes the empty set in its variational
definition. The converse would wrongly assert an essential bound. -/
theorem dual_of_finite_error (ht : 0 < t) (finite : sourceError w ν g f t < ∞) :
    ∃ F, RepresentsSource w ν g f F := by
  apply (shifted_iff_dual w ν ht).mp
  by_contra! h
  simp [sourceError, ht, h] at finite

include w in
/-- Uniqueness is a.e. for Sobolev data. It does not require an
a priori bound on the solution or the right hand side. -/
theorem ChartSolution.unique_ae (solve : b.PoissonTests g.val ν)
    (hu : ChartSolution ν g u f) (hv : ChartSolution ν g v f) :
    u =ᵐ[b.probability ν] v := by
  have eq : hu.data ν = hv.data ν := by
    apply distributionL_unique ν (g := g) solve ((hu.data_centered ν).trans (hv.data_centered ν).symm)
    exact LinearMap.ext fun ξ => ((hu.tested w ν).distribution w ν ξ).trans
      ((hv.tested w ν).distribution w ν ξ).symm
  exact (hu.data_ae ν).symm.trans (eq.symm ▸ hv.data_ae ν)

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (p : SlicePoisson g E Y)

include p in
/-- Existence and uniqueness as an L² class. The duality and mean
conditions are properties of the prescribed source alone. -/
theorem normalized_solvable_iff {G : Z →L[ℝ] Z} (green : b.IsGreen g.val ν G) :
    (∃! y : H, ChartSolution ν g y f) ↔
      (∫ x, f x ∂g.val.probability ν) = 0 ∧ ∃ F, RepresentsSource w ν g f F := by
  have solve := slicePoisson_tests w ν p
  constructor
  · rintro ⟨y, h, _⟩
    exact ⟨(h.tested w ν).source_mean, (h.source_dual w ν p).exists⟩
  rintro ⟨mean, dual⟩
  obtain ⟨z, hz⟩ := (shifted_iff_dual w ν zero_lt_one).mpr dual
  have eq (ξ : a.Test) : testPairing b ν (j z) ξ - distributionL ν g (j z) ξ =
      -(∫ x, ξ.val x * f x ∂g.val.probability ν) := by
    have e := hz.2 ξ
    rw [b.shiftedEnergy_test, inv_one, one_mul] at e
    exact e
  have zero : (∫ x, j z x ∂b.probability ν) = 0 := by
    have h := eq (a.constant 1)
    rw [testPairing_apply, distributionL_apply] at h
    simpa [ComplexCover.constant, g.val.laplacian_const, mean] using h
  let F : Z := ⟨j z, (mem_centeredL2 _).mpr zero⟩
  let y : H := j z + (G F).val
  have hy : TestedLaplacian ν g y f := by
    refine ⟨hz.1, fun ξ => ?_⟩
    have e : -distributionL ν g (G F).val ξ = testPairing b ν (j z) ξ :=
      DFunLike.congr_fun ((isGreen_iff_distribution w ν g G).mp green F) ξ
    rw [← b.lcmaL2_inner_eq_integral w ν g]
    change distributionL ν g (j z + (G F).val) ξ = _
    rw [map_add, LinearMap.add_apply]
    have id := eq ξ
    rw [← e, sub_eq_add_neg, ← neg_add, neg_inj] at id
    exact (add_comm _ _).trans id
  have my : (∫ x, y x ∂b.probability ν) = 0 :=
    (mem_centeredL2 _).mp ((centeredL2 _).add_mem F.property (G F).property)
  obtain ⟨D, hD⟩ := dual
  have reg := (hy.chartW12_iff_dual w ν p).mpr ⟨D, hD, fun _ h => h.unique w ν hD⟩
  have sol : ChartSolution ν g y f := ⟨reg, my, hy.integrable, hy.equation⟩
  exact ⟨y, sol, fun _ h => Lp.ext (h.unique_ae w ν solve sol)⟩

include w in
/-- Changing representatives preserves the Sobolev condition, normalization
and the equation in the moving volume. -/
theorem ChartSolution.congr_ae (h : ChartSolution ν g u f)
    (eq : u =ᵐ[b.probability ν] v) : ChartSolution ν g v f := by
  have moving : u =ᵐ[g.val.probability ν] v := by
    rw [← b.energy_volume w ν g]
    exact (b.energyFamily w ν g).ae_volume_iff.mpr eq
  refine ⟨b.chartW12_congr ν h.sobolev eq,
    (integral_congr_ae eq.symm).trans h.centered, h.integrable, fun ξ => ?_⟩
  exact (integral_congr_ae (moving.symm.mono fun x e => congrArg (· * _) e)).trans (h.equation ξ)

/-- A concrete sufficient condition for membership in the dual. The norm
is taken after the volume conversion, with no lower density constant. -/
theorem dual_of_weighted_L2 (hf : Integrable f (g.val.probability ν))
    (h : MemLp (fun x => -(Real.exp (b.ratio g.val x) * f x)) 2 (b.probability ν)) :
    ∃ F, RepresentsSource w ν g f F := by
  let z := h.toLp _
  refine ⟨(innerSL ℝ z).comp (bg).inclusion, hf, fun ξ => ?_⟩
  change ⟪z, (bg).inclusion ((bg).ofTest ξ)⟫ = _
  rw [EnergyCore.inclusion_ofTest, real_inner_comm]
  change testPairing b ν z ξ = _
  rw [testPairing_apply]
  exact integral_congr_ae (h.coeFn_toLp.mono fun x e => congrArg (ξ.val x * ·) e)

include w in
/-- The usual pointwise equation supplies all four weak hypotheses. -/
theorem ChartSolution.of_classical (hu : a.Twice u)
    (mean : (∫ x, u x ∂b.probability ν) = 0) (eq : ∀ x, g.val.laplacian u x = f x) :
    ChartSolution ν g u f := by
  rw [← funext eq]
  let ξ : a.Test := ⟨u, hu⟩
  have sob : a.ChartW12 ν u := by
    apply b.chartW12_of_energy w ν g ((core).ofTest ξ)
    rw [EnergyCore.inclusion_ofTest]
    exact b.testL2_ae ν ξ
  refine ⟨sob, mean, (TestedLaplacian.classical w ν g ξ).integrable, fun η => ?_⟩
  simp only [Potential.probability, integral_smul_measure,
    g.val.integral_laplacian_symm η.property hu w ν]

end LCMA
