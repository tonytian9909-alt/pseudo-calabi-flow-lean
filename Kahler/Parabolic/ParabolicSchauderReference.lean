module

public import Kahler.BoundedComparison
public import Kahler.HessianHolder
public import Kahler.Parabolic.SchauderCoordinates
import Kahler.CauchyBounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A real-coordinate Schauder reference

Lunardi, Analytic Semigroups and Optimal Regularity in Parabolic
Problems, §5.1.1, Theorem 5.1.4(iv), (5.1.20), pp. 184–185.
Use only the existence and spatial estimates for the zero-initial
solution on [0,1]. Bounded classical uniqueness is proved separately.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Function

variable {d : ℕ} {β : ℝ}
local notation "W" => EuclideanSpace ℝ (Fin d)

/-- A symmetric real matrix field with bounded Hölder entries. -/
def MatrixUniform (β : ℝ) (a : W → Fin d → Fin d → ℝ) : Prop :=
  (∀ x i j, a x i j = a x j i) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ x z : W, c * ‖z‖^2 ≤ ∑ i, ∑ j, a x i j * z i * z j) ∧
  (∀ i j, UniformContinuous (fun x => a x i j) ∧ Holder.size β (fun x => a x i j) < ⊤)

def matrixOperator (a : Fin d → Fin d → ℝ) : Hess W →L[ℝ] ℝ :=
  ∑ i, ∑ j, a i j • (ContinuousLinearMap.apply ℝ ℝ (axis j)).comp
    (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) (axis i))

theorem matrixOperator_apply (a : Fin d → Fin d → ℝ) (H : Hess W) :
    matrixOperator a H = ∑ i, ∑ j, a i j * H (axis i) (axis j) := by
  simp only [matrixOperator, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rfl

/-- The summand involving all ordered second derivatives in the norm
on p. 176. The source norm takes the supremum in time after summing
both parts of the spatial norm (p. 175). No time modulus enters C. -/
def Lunardi (d : ℕ) (β : ℝ) : Prop :=
  0 < d → 0 < β → β < 1 →
  ∀ a : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ, MatrixUniform β a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      UniformContinuousOn (uncurry f) (Icc 0 1 ×ˢ univ) →
      Holder.spatial β (Icc 0 1) f < ⊤ →
      ∃ v, BoundedClassical (fun x => matrixOperator (a x)) v f ∧
        (∑ i, ∑ j, Holder.spatial β (Icc (0:ℝ) 1) (fun t x =>
          fderiv ℝ (fderiv ℝ (v t)) x (axis i) (axis j))) ≤
            ENNReal.ofReal C * Holder.spatial β (Icc 0 1) f

theorem Uniform.matrix {A : W → Hess W →L[ℝ] ℝ} (ha : Uniform β A) (hp : 0 < β) :
    MatrixUniform β (fun x => matrixCoeff (A x)) := by
  obtain ⟨⟨c,hc,ell⟩,M,hm,cap,diff⟩ := ha
  refine ⟨fun x => matrixCoeff_symm (A x), ⟨c,hc,fun x => matrixCoeff_elliptic (ell x)⟩,
    fun i j => ?_⟩
  have fin : Holder.size β (fun x => matrixCoeff (A x) i j) < ⊤ := by
    refine lt_of_le_of_lt (Holder.size_le hm hm ?_ ?_) ENNReal.ofReal_lt_top
    · exact fun x => (abs_matrixCoeff_le _ i j).trans (cap x)
    · intro x y
      rw [mul_comm]
      exact (abs_matrixCoeff_sub_le _ _ i j).trans (diff x y)
  exact ⟨Holder.uniformContinuous hp fin,fin⟩

/-- Only the symmetric part is visible to a classical solution. -/
theorem BoundedClassical.of_matrix {A : W → Hess W →L[ℝ] ℝ} {v f : ℝ → W → ℝ}
    (p : BoundedClassical (fun x => matrixOperator (matrixCoeff (A x))) v f) :
    BoundedClassical A v f := by
  refine ⟨p.bounded,p.cont,p.initial,p.spatial,fun t ht x => ?_⟩
  have eq := p.equation t ht x
  rw [matrixOperator_apply, ← apply_eq_matrixCoeff _ _
    ((p.spatial t ht).contDiffAt.isSymmSndFDerivAt (by simp))] at eq
  exact eq

theorem Lunardi.euclidean (ref : Lunardi d β) (hd : 0 < d) (hp : 0 < β) (hl : β < 1) :
    WholeSpace W β := by
  intro A ha
  obtain ⟨C,hc,solve⟩ := ref hd hp hl _ (ha.matrix hp)
  refine ⟨2*C, by positivity, fun v f p B hb size holder t ht x y => ?_⟩
  have source := Holder.spatial_le hb hb size holder
  obtain ⟨w,q,bound⟩ := solve f p.uniform_source (source.trans_lt ENNReal.ofReal_lt_top)
  rw [p.classical.unique q.of_matrix ha ht]
  apply Holder.norm_sub_le (by positivity)
  have cost : ENNReal.ofReal C * Holder.spatial β (Icc 0 1) f ≤ ENNReal.ofReal (2*C*B) := by
    rw [show 2*C*B = C*(B+B) by ring, ENNReal.ofReal_mul hc]
    exact mul_le_mul_right source _
  exact (hess_quotient_le_sum (β := β) ht
    (fun s => fderiv ℝ (fderiv ℝ (w s))) (x,y)).trans (bound.trans cost)

theorem Lunardi.complex {n : ℕ} (ref : Lunardi (2*n) β) (hn : 0 < n)
    (hp : 0 < β) (hl : β < 1) : WholeSpace (Fin n → ℂ) β := by
  let e : EuclideanSpace ℝ (Fin (2*n)) ≃L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])
  exact (ref.euclidean (by positivity) hp hl).of_equiv e hp

end Kahler.Schauder
