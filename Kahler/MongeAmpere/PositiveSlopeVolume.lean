module

public import Kahler.MongeAmpere.LogVolumeChart
public import Kahler.PerturbedForm
public import Kahler.MongeAmpere.PositiveSlopeEquation
import Kahler.RechartDescent
import Mathlib.Tactic.Ring

/-! # Positive-slope complex Monge–Ampère in two presentations

Test the real exterior-power identity in a single holomorphic coordinate
system at each point. Transport both the positivity test and the determinant
equation to every chart before using the elliptic solver in a flow argument.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open Matrix ComplexCoordinates Filter
open scoped ComplexOrder ContDiff Manifold Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

/-- There is no choice of reference density. The same Jacobian factor
appears on both sides of the local ratio. -/
theorem positive_ratio_iff (G H : a.Form) (R : M → ℝ) :
    (∀ p, (H.coeff (a.index p) (a.point p)).PosDef ∧
      (H.coeff (a.index p) (a.point p)).det =
        (Real.exp (R p) : ℂ) * (G.coeff (a.index p) (a.point p)).det) ↔
    (∀ i y, y ∈ (a.e i).source → (H.coeff i y).PosDef) ∧
      ∀ i y, y ∈ (a.e i).source →
        (H.coeff i y).det = (Real.exp (R (a.e i y)) : ℂ) * (G.coeff i y).det := by
  constructor
  · intro test
    constructor
    · intro i y hy
      have hj := a.mem (a.e i y)
      rw [H.change hy hj]
      exact PosDef.mul_mul_conjTranspose_same (test (a.e i y)).1
        (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr (a.tr_unit hy hj)))
    · intro i y hy
      have hj := a.mem (a.e i y)
      have eq := (test (a.e i y)).2
      rw [H.change hy hj, G.change hy hj]
      simp only [det_mul]
      unfold tr
      simp only [Function.comp_apply]
      unfold point at eq
      rw [eq]
      ring
  · rintro ⟨pos,eq⟩ p
    refine ⟨pos _ _ (a.point_mem p), ?_⟩
    simpa only [a.point_eq] using eq _ _ (a.point_mem p)

/-- Forcing is evaluated at the point itself, independently of its chart. -/
def RealVolume (G : a.Form) (ψ R : M → ℝ) : Prop :=
  letI := a.realAtlas
  ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) ∞ ψ ∧
    ∀ p, IsRealVolumeSolution (Fintype.card ι)
      (fun _ => Complex.I • ContinuousLinearMap.id ℝ (ι → ℂ))
      (ψ ∘ a.e (a.index p)) (a.point p)
      (fundamental (G.coeff (a.index p) (a.point p))) (R p)

theorem realVolume_iff {G : a.Form} (hG : G.IsKahler) (ψ R : M → ℝ) :
    letI := a.realAtlas
    G.RealVolume ψ R ↔
      ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian ψ i y).PosDef) ∧
      ∀ i y, y ∈ (a.e i).source →
        (G.coeff i y + a.hessian ψ i y).det =
          (Real.exp (R (a.e i y)) : ℂ) * (G.coeff i y).det := by
  let := a.realAtlas
  apply and_congr_right
  intro sm
  have smooth : a.SmoothScalar ψ :=
    fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  refine Iff.trans ?_ (positive_ratio_iff G (G.addHessian smooth) R)
  apply forall_congr'
  intro p
  exact isRealVolumeSolution_iff (ContinuousLinearEquiv.refl ℝ (ι → ℂ))
    (J := fun _ => Complex.I • ContinuousLinearMap.id ℝ (ι → ℂ))
    (x := a.point p) (f := ψ ∘ a.e (a.index p))
    (Eventually.of_forall (fun _ _ => rfl)) EventuallyEq.rfl
    (((smooth _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem p))).of_le (by simp))
    (fun _ _ => rfl) (hG.positive _ _ (a.point_mem p)) _

/-- The existence input in the real volume convention, with positive
slope, arbitrary smooth forcing and no restriction on the additive constant. -/
def PositiveSlopeVolume (G : a.Form) : Prop :=
  letI := a.realAtlas
  CompactSpace M → T2Space M → ConnectedSpace M →
  IsManifold 𝓘(ℂ, ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler →
    ∀ F : M → ℝ, ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) ∞ F → ∀ k : ℝ, 0 < k →
      ∃ ψ : M → ℝ, G.RealVolume ψ (fun p => F p + k * ψ p)

/-- This conversion proves neither existence statement in isolation. -/
theorem positiveSlopeVolume_iff_yauEquation {G : a.Form} :
    G.PositiveSlopeVolume ↔ G.YauEquation := by
  let := a.realAtlas
  unfold PositiveSlopeVolume YauEquation
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hG =>
    forall_congr' fun F => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  apply exists_congr
  intro ψ
  rw [realVolume_iff hG]
  simp only [add_comm (F _)]

end Kahler.ComplexCover.Form
