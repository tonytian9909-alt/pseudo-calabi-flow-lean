module

public import LCMA.PrescribedExponent
public import LCMA.SmoothEstimates

/-! # Linearized super-potentials on a family of Kähler metrics

The constants come from the weak estimates. The fixed-slice smooth
regularity input does not change them. The comparison and the
prescribed-exponent result do not require a uniform ellipticity ratio.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ}
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "J" => ContinuousMap.toLp 2 (μ) ℝ

open SuperTest
local notation "P" => SuperTest ν g

/-- Results for one solution with the same constants as in Theorem 1.4. -/
structure SuperEstimates (w : a.Partition) (s : ModulusConstants)
    (hb : b.Smooth) (hg : g.val.Smooth) (sol : ChartSolution ν g u f) : Prop
    extends SolutionEstimates w ν s sol where
  norm : (⨆ v : P, ENNReal.ofReal |v.potential f|) = eLpNorm u ∞ (μ)
  oscillation : (⨆ v : P, ⨆ z : P, ENNReal.ofReal |v.potential f - z.potential f|) =
      SmoothProbability.essentialOscillation (sol.data ν)
  comparison : ∀ t : ℝ, 0 < t → sourceError w ν g f t ≤ SuperTest.modulus ν g f (2*t) ∧
      SuperTest.modulus ν g f (2*t) ≤ 4 * sourceError w ν g f t
  continuous_iff : (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u) ↔
      UniformContinuous (fun v : P => v.potential f)
  holder_iff : (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧
      ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
      ∃ σ A : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 ≤ A ∧ HolderBound σ A (fun v : P => v.potential f)
  prescribed : ∀ {γ K : ℝ}, 0 < γ → γ ≤ 1 → 0 ≤ K →
      ((∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) ↔
      ∀ v z : P, |v.potential f - z.potential f| ≤ K * dualDistance hb hg γ v z)
  seminorm : ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      bestBound (fun K => ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) =
      bestBound (fun K => ∀ v z : P,
        |v.potential f - z.potential f| ≤ K * dualDistance hb hg γ v z)

theorem SolutionEstimates.superPotential {w : a.Partition} {s : ModulusConstants}
    {sol : ChartSolution ν g u f} (est : SolutionEstimates w ν s sol)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : SlicePoisson g E Y) (hb : b.Smooth) (hg : g.val.Smooth)
    (reg : SmoothElliptic g) : SuperEstimates w s hb hg sol := by
  have cmp := fun (t : ℝ) (ht : 0 < t) => SuperTest.comparison w p hb hg reg sol ht
  exact ⟨est,norm_identity w p hb hg reg sol,oscillation_identity w p hb hg reg sol,
    cmp,SuperTest.continuous_iff est cmp,SuperTest.holder_iff est cmp hb hg,
    fun {_ _} => prescribed_iff hb hg w p reg sol,
    fun {_} => seminorm_identity hb hg w p reg sol⟩

/-- Choose all exponents and constants before the moving metric, the
weak solution and its source. No new uniform constants are extracted
from the fixed-slice Schauder theorem. -/
def UniformSuperEstimates (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hb : b.Smooth) : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ → ∃ s : ModulusConstants,
    ∀ (g : b.SameClass) (hg : g.val.Smooth),
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      MixedEstimates w ν g s Λ ∧
      ∀ {u f : X → ℝ} (sol : ChartSolution ν g u f), SuperEstimates w s hb hg sol

theorem UniformWeakEstimates.superPotential {w : a.Partition} (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (reg : ∀ g : b.SameClass, SmoothElliptic g)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (solve : ∀ g : b.SameClass, g.val.Smooth → SlicePoisson g E Y) :
    UniformSuperEstimates w ν hb := by
  intro l Λ hl le
  obtain ⟨s,cap⟩ := e l Λ hl le
  refine ⟨s,fun g hg rho => ?_⟩
  have mixedEst := cap g hg rho
  exact ⟨mixedEst,fun sol =>
    (mixedEst.solution sol).superPotential (solve g hg) hb hg (reg g)⟩

end LCMA
