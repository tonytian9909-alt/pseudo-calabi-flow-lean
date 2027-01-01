module

public import Kahler.ComplexIdentityComponent
public import Kahler.PerturbedVolume

/-! # Recover a metric pullback from the Hermitian pairing

Vectors in the row convention are linear in the first slot and conjugate
linear in the second. The complex differential is evaluated before its
matrix is expressed using the real coordinate directions.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ComplexCoordinates.congruence_of_pair
    {F : (ι → ℂ) → ι → ℂ} {y : ι → ℂ} (d : DifferentiableAt ℂ F y)
    {A B : Matrix ι ι ℂ}
    (pair : ∀ v w, v ⬝ᵥ (A *ᵥ star w) = fderiv ℂ F y v ⬝ᵥ (B *ᵥ star (fderiv ℂ F y w))) :
    A = jac F y * B * (jac F y)ᴴ := by
  ext i j : 1
  have basis : X i ⬝ᵥ (A *ᵥ star (X j)) = A i j := by
    simp [X, Pi.star_single, single_dotProduct]
  rw [← basis, pair, dotProduct_mulVec]
  simp only [vecMul, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    jac_apply d]

namespace ComplexCover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}

/-- Equality of Hermitian pairings under the complex differential. The first
field is the pullback of the second, with no choice of potential. -/
def PullsCoefficients (a : ComplexCover ι κ M)
    (A B : κ → (ι → ℂ) → Matrix ι ι ℂ) (σ : C(M,M)) : Prop :=
  ∀ i j y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e j).target →
    let F := a.inCharts σ i j
    ∀ v w : ι → ℂ, v ⬝ᵥ (A i y *ᵥ star w) =
      fderiv ℂ F y v ⬝ᵥ (B j (F y) *ᵥ star (fderiv ℂ F y w))

def Form.pullsPerturbation (G : a.Form) (f g : M → ℝ) (σ : C(M,M)) : Prop :=
  a.PullsCoefficients (a.testForm G.coeff f) (a.testForm G.coeff g) σ

theorem Potential.metricPull_of_coefficients {u v : a.Potential} {σ : C(M,M)}
    (d : a.ComplexDifferentiable σ) (pull : a.PullsCoefficients v.metric u.metric σ) :
    u.MetricPull v σ :=
  fun {_ _ _} hi hj => congruence_of_pair (d.differentiable hi hj) (pull _ _ _ hi hj)

theorem Potential.Represents.metricPull_of_pair {b u v : a.Potential} {f g : M → ℝ}
    (p : b.Represents u f) (q : b.Represents v g) {σ : C(M,M)}
    (d : a.ComplexDifferentiable σ)
    (pull : (Form.metric b).pullsPerturbation g f σ) :
    u.MetricPull v σ := by
  apply Potential.metricPull_of_coefficients d
  intro i j y hi hj
  have eq := pull i j y hi hj
  have mem : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
  simpa only [Form.metric, testForm, q.gram hi, p.gram mem, add_sub_cancel] using eq

end ComplexCover
end Kahler
