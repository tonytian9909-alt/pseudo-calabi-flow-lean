module

public import Kahler.TopFormLocal
public import Kahler.Dbar.DbarVolume
public import Kahler.Dbar.DbarDistribution
public import Kahler.Dbar.WeightCurvature
public import Kahler.UnitaryFormEnergy
import Kahler.ClosedForm

/-! # The volume convention in the weighted ∂̄ estimate

Demailly, *Multiplier ideal sheaves and analytic methods in algebraic
geometry*, Corollary 5.3, for (n,1)-forms on a coordinate domain.
The metric volume is ωⁿ/n!. Passing to determinant density preserves
the exact curvature constant and the weak equation. The common estimate is parametrized by the
regularity of the line bundle weight. Its C² case suffices for the flow.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian Topology
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder ContDiff Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Changing only the common measure in the two energy integrals
by a finite positive factor leaves the bound 1/δ unchanged. -/
theorem DbarBound.of_volume_smul {ν μ μ' : Measure (ι → ℂ)}
    {U : Set (ι → ℂ)} {P Ψ : (ι → ℂ) → ℝ} {δ : ℝ}
    (solve : DbarBound ν μ U P Ψ δ) {c : ENNReal} (hc : c ≠ 0) (fin : c ≠ ⊤)
    (mass : μ = c • μ') : DbarBound ν μ' U P Ψ δ := by
  intro G localG closed int
  have data := int.smul_measure fin
  rw [← mass] at data
  obtain ⟨u,hu,iu,le⟩ := solve G localG closed data
  rw [mass] at iu le
  refine ⟨u,hu,(integrable_smul_measure hc fin).mp iu,?_⟩
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_left_comm (1/δ)] at le
  exact le_of_mul_le_mul_left le (ENNReal.toReal_pos hc fin)

theorem WeightedDbar.of_volume_smul {ν : Measure (ι → ℂ)}
    {dV dV' : Set (ι → ℂ) → ((ι → ℂ) → Matrix ι ι ℂ) → Measure (ι → ℂ)}
    (solve : WeightedDbar ν dV) {c : ENNReal} (hc : c ≠ 0) (fin : c ≠ ⊤)
    (vol : ∀ U, MeasurableSet U → ∀ A, (∀ y ∈ U, (A y).PosDef) → dV U A = c • dV' U A) :
    WeightedDbar ν dV' := by
  intro haar hn U domain P smooth A pos δ hd Ψ reg curv
  exact (solve haar hn U domain P smooth pos δ hd Ψ reg curv).of_volume_smul hc fin
    (vol U domain.isOpen.measurableSet A pos)

/-- Demailly, Corollary 5.3, on the trivial line bundle in degree (n,1).
Take a smooth positive Kähler form with a global potential. The predicate R specifies the
allowed weights φ on U. Curvature is tested as a current,
and the two squared norms are computed in the same unitary frame. -/
def DemaillyFor (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Set (ι → ℂ) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  0 < Fintype.card ι →
    ∀ U : Set (ι → ℂ), ∀ dom : PSHDomain U, ∀ P : (ι → ℂ) → ℝ, ContDiffOn ℝ ∞ P U →
    let A := gram X Y (complexify P)
    (∀ z ∈ U, (A z).PosDef) → ContDiffOn ℝ ∞ A U →
    (∀ z ∈ U, extDeriv (fundamental ∘ A) z = 0) →
    ∀ e, UnitaryOn U A e →
    ∀ δ : ℝ, 0 < δ → ∀ φ : (ι → ℂ) → ℝ, R U φ →
    PositiveLeviCurrent volume U (fun z => 2 * φ z - δ * P z) →
    let μ := fundamentalVolume volume U A
    ∀ G : (ι → ℂ) → ι → ℂ, (∀ j, LocallyIntegrableOn (fun z => G z j) U volume) →
    DistributionClosed volume ⟨U,dom.isOpen⟩ G → Integrable (mixedEnergyIn e φ G) μ →
    ∃ u : (ι → ℂ) → ℂ, AEStronglyMeasurable u μ ∧
      DistributionDbarEq volume ⟨U,dom.isOpen⟩ u G ∧
      Integrable (topEnergyIn e φ u) μ ∧
      (∫ z, topEnergyIn e φ u z ∂μ) ≤ (1/δ) * ∫ z, mixedEnergyIn e φ G z ∂μ

/-- Only regular weights, including all positive regularizations of a pole. -/
def DemaillyC2 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  DemaillyFor ι (fun U φ => ContDiffOn ℝ 2 φ U)

variable {R S : Set (ι → ℂ) → ((ι → ℂ) → ℝ) → Prop}

theorem DemaillyFor.restrict (solve : DemaillyFor ι R)
    (le : ∀ U, IsOpen U → ∀ φ, S U φ → R U φ) : DemaillyFor ι S := by
  intro hn U dom P sm A pos reg closed e frame δ hd φ admissible
  exact solve hn U dom P sm pos reg closed e frame δ hd φ (le U dom.isOpen φ admissible)

/-- In either regularity class recover local L¹ from measurability, energy
and a local essential upper bound on Ψ. The division by two concerns the
line metric only. The curvature parameter is unchanged. -/
theorem DemaillyFor.solve_weight (solve : DemaillyFor ι R) (hn : 0 < Fintype.card ι)
    {U : Set (ι → ℂ)} (dom : WeaklyPseudoconvex U) {P Ψ : (ι → ℂ) → ℝ}
    (sm : ContDiffOn ℝ ∞ P U) (pos : ∀ z ∈ U, (gram X Y (complexify P) z).PosDef)
    {δ : ℝ} (hd : 0 < δ) (admissible : R U (fun z => Ψ z / 2))
    (upper : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ᵐ y ∂volume.restrict V, Ψ y ≤ C)
    (curv : PositiveLeviCurrent volume U (fun z => Ψ z - δ * P z)) :
    DbarBound volume (fundamentalVolume volume U (gram X Y (complexify P))) U P Ψ δ := by
  unfold DbarBound
  intro A G loc closed int
  have op := dom.isOpen
  have smooth : ContDiffOn ℝ ∞ A U := fun z hz =>
    (contDiff_gram X Y ((smooth_complexify sm).contDiffAt (op.mem_nhds hz))
      (m := ∞) (by simp)).contDiffWithinAt
  have geom : ∀ z ∈ U, extDeriv (fundamental ∘ A) z = 0 := by
    intro z hz
    exact (closed_iff_rowClosed ((smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
      ((op.eventually_mem hz).mono fun _ hy => (pos _ hy).isHermitian)).mpr
      (rowClosed_gram (((smooth_complexify sm).contDiffAt (op.mem_nhds hz)).of_le (by simp)))
  obtain ⟨e,frame⟩ := exists_unitaryOn pos
  have gt := frame.mixedEnergy_eq (ν := volume) op Ψ G
  have curvature : PositiveLeviCurrent volume U (fun z => 2 * (Ψ z / 2) - δ * P z) := by
    simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using curv
  obtain ⟨u,meas,eq,energy,bound⟩ := solve hn U dom.pshDomain P sm pos smooth geom e frame δ hd
    (fun z => Ψ z / 2) admissible
    curvature G loc ((dbarClosed_iff_distribution op loc).mp closed) ((integrable_congr gt).mpr int)
  have ut := frame.topEnergy_eq (ν := volume) op Ψ u
  rw [integral_congr_ae ut, integral_congr_ae gt] at bound
  have intU := (integrable_congr ut).mp energy
  have iu := locallyIntegrableOn_of_topFormEnergy op smooth.continuousOn pos meas intU upper
  exact ⟨u,(hasWeakDbar_iff_distribution op).mpr ⟨iu,loc,eq⟩,intU,bound⟩

theorem DemaillyC2.weighted (solve : DemaillyC2 ι) :
    WeightedDbar (volume : Measure (ι → ℂ)) (fundamentalVolume volume) := by
  intro _ hn U dom P sm A pos δ hd Ψ reg curv
  have posCur := ((line_curvature_iff volume dom.isOpen reg (sm.of_le (by simp)) δ).mpr curv).current
    dom.isOpen
  refine DemaillyFor.solve_weight solve hn dom sm pos hd (reg.div_const 2) ?_ posCur
  intro x hx
  have atx := reg.continuousOn.continuousAt (dom.isOpen.mem_nhds hx)
  have near := atx.preimage_mem_nhds (gt_mem_nhds (lt_add_one (Ψ x)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨_,Metric.ball_mem_nhds x hr,Ψ x + 1,
    (ae_restrict_mem measurableSet_ball).mono fun y hy => (show Ψ y < Ψ x + 1 from sub hy).le⟩

theorem DemaillyC2.dbarL2 (solve : DemaillyC2 ι) : DbarL2 (volume : Measure (ι → ℂ)) := by
  refine WeightedDbar.of_volume_smul (c := ENNReal.ofReal ((2:ℝ)^Fintype.card ι))
    solve.weighted (by positivity) ENNReal.ofReal_ne_top ?_
  intro U hU A pos
  exact fundamentalVolume_eq ((ae_restrict_mem hU).mono fun y hy => (pos y hy).posSemidef)

end Kahler
