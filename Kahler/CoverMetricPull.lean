module

public import Kahler.Energy.CoverAubinDensity

/-! # Transport along a segment of Kähler metrics

The two endpoint metrics and the background Ricci form are compared
in the same pair of charts by one change of frame at each point.
Neither a continuous choice of frames nor a relation between volume
measures is needed for the two scalar identities.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix Set ComplexCoordinates MatrixCalculus
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

/-- Joint pullback of the endpoint metrics and the Ricci form of the
first endpoint. The matrix acts on column vectors. -/
def SegmentPull (b u b' u' : a.Potential) (σ : M → M) : Prop :=
  ∀ x, ∃ (i j : κ) (y z : ι → ℂ), y ∈ (a.e i).source ∧ z ∈ (a.e j).source ∧
    a.e i y = x ∧ a.e j z = σ x ∧ ∃ A : Matrix ι ι ℂ, IsUnit A.det ∧
      b'.metric i y = Aᴴ * b.metric j z * A ∧
      u'.metric i y = Aᴴ * u.metric j z * A ∧
      b'.chartRicci i y = Aᴴ * b.chartRicci j z * A

namespace SegmentPull
variable {b u b' u' : a.Potential} {σ : M → M}

/-- The chart Jacobians in `ComplexCoordinates` use rows for the source
directions. Taking the adjoint converts between the two conventions. -/
theorem congruence_iff : SegmentPull b u b' u' σ ↔
    ∀ x, ∃ (i j : κ) (y z : ι → ℂ), y ∈ (a.e i).source ∧ z ∈ (a.e j).source ∧
      a.e i y = x ∧ a.e j z = σ x ∧ ∃ A : Matrix ι ι ℂ, IsUnit A.det ∧
        b'.metric i y = A * b.metric j z * Aᴴ ∧
        u'.metric i y = A * u.metric j z * Aᴴ ∧
        b'.chartRicci i y = A * b.chartRicci j z * Aᴴ := by
  constructor <;> intro h x <;>
    obtain ⟨i,j,y,z,hy,hz,ey,ez,A,ha,hb,hu,hr⟩ := h x
  all_goals
    refine ⟨i,j,y,z,hy,hz,ey,ez,Aᴴ,by rw [det_conjTranspose]; exact ha.star,?_⟩
    simpa only [conjTranspose_conjTranspose] using And.intro hb (And.intro hu hr)

variable (h : SegmentPull b u b' u' σ)
include h

/-- Move the witness into any prescribed chart on the pullback side.
This is useful for transporting tensor inequalities to the entire atlas. -/
theorem congruenceAt {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    ∃ (j : κ) (z : ι → ℂ), z ∈ (a.e j).source ∧ a.e j z = σ (a.e i y) ∧
      ∃ A : Matrix ι ι ℂ, IsUnit A.det ∧
        b'.metric i y = A * b.metric j z * Aᴴ ∧
        u'.metric i y = A * u.metric j z * Aᴴ ∧
        b'.chartRicci i y = A * b.chartRicci j z * Aᴴ := by
  obtain ⟨k,j,w,z,hw,hz,ew,ez,A,ha,hb,hu,hR⟩ := congruence_iff.mp h (a.e i y)
  have hk : a.e i y ∈ (a.e k).target := ew ▸ (a.e k).map_source hw
  have he : a.tr i k y = w := by
    change (a.e k).symm (a.e i y) = w
    rw [← ew, (a.e k).left_inv hw]
  refine ⟨j,z,hz,ez,jac (a.tr i k) y * A,?_,?_⟩
  · rw [det_mul]
    exact (a.tr_unit hy hk).mul ha
  · rw [b'.congruence hy hk, u'.congruence hy hk, b'.chartRicci_transition hy hk,
      he, hb, hu, hR]
    simp only [conjTranspose_mul, Matrix.mul_assoc, and_self]

/-- No loss in the Ricci upper bound, independently of the pullback. -/
theorem ricciUpper {C : ℝ} (upper : ∀ i y, y ∈ (a.e i).source →
    ((C : ℂ) • b.metric i y - b.chartRicci i y).PosSemidef) :
    ∀ i y, y ∈ (a.e i).source →
      ((C : ℂ) • b'.metric i y - b'.chartRicci i y).PosSemidef := by
  intro i y hy
  obtain ⟨j,z,hz,_,A,_,hb,_,hR⟩ := h.congruenceAt hy
  have e := (upper j z hz).mul_mul_conjTranspose_same A
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hb, ← hR] at e
  exact e

/-- The very same change of frame works throughout the affine segment. -/
theorem segment (r : ℝ) (hr : r ∈ Icc 0 1) :
    SegmentPull b (b.segment u r) b' (b'.segment u' r) σ := by
  intro x
  obtain ⟨i,j,y,z,hy,hz,ey,ez,A,ha,hb,hu,hR⟩ := h x
  refine ⟨i,j,y,z,hy,hz,ey,ez,A,ha,hb,?_,hR⟩
  rw [b'.segment_metric u' hr hy, b.segment_metric u hr hz, hu, hb]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]

theorem ratio_eq (x : M) : b'.ratio u' x = b.ratio u (σ x) := by
  obtain ⟨i,j,y,z,hy,hz,ey,ez,A,_,hb,hu,_⟩ := congruence_iff.mp h x
  rw [← ez, ← ey, b'.ratio_eq u' hy, b.ratio_eq u hz]
  exact congrArg Complex.re (logDet_sub_congruence hu hb
    (u'.metric_det_pos hy).ne' (b'.metric_det_pos hy).ne')

theorem traceRicci_eq (x : M) :
    (b'.frame u' x).traceRicci = (b.frame u (σ x)).traceRicci := by
  obtain ⟨i,j,y,z,hy,hz,ey,ez,A,ha,_,hu,hR⟩ := congruence_iff.mp h x
  rw [← ez, ← ey, b'.traceRicci_chart u' hy, b.traceRicci_chart u hz]
  exact congrArg Complex.re (relative_trace_change ha hu hR)

theorem ratio (r : ℝ) (hr : r ∈ Icc 0 1) (x : M) :
    b'.ratio (b'.segment u' r) x = b.ratio (b.segment u r) (σ x) :=
  (h.segment r hr).ratio_eq x

theorem ricci (r : ℝ) (hr : r ∈ Icc 0 1) (x : M) :
    (b'.frame (b'.segment u' r) x).traceRicci =
      (b.frame (b.segment u r) (σ x)).traceRicci :=
  (h.segment r hr).traceRicci_eq x

end SegmentPull
end Kahler.ComplexCover.Potential
