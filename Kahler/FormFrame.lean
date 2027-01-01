module

public import Kahler.ContinuousFrame
public import Kahler.FormFamily
public import Kahler.CoverPartition
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # An isometric realization of Hermitian forms on a finite cover

Each chart contributes the entries in a continuous normal frame, weighted
by the square root of the cutoff. The combined vector has the intrinsic
pointwise norm even on overlaps. It takes values in a fixed Hilbert space,
so limits may be taken in ordinary vector-valued L².
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open Matrix MatrixCalculus

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
  {G : a.Form} (hp : G.Positive)

def frameCoeff (G T : a.Form) (i : κ) (j k : ι) (x : X) : ℂ :=
  let y := (a.e i).symm x
  let B := normalizer (G.coeff i y)
  Real.sqrt (a.cutoffs.w i x) • (B * T.coeff i y * Bᴴ) j k

include hp in
theorem continuous_frameCoeff (T : a.Form) (i : κ) (j k : ι) :
    Continuous (frameCoeff G T i j k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ (a.e i).target
  · have h := continuousOn_normalizer.comp (G.cont i) (fun y hy => hp i y hy)
    have u := ((h.mul (T.cont i)).mul h.star).comp (a.e i).continuousOn_symm
      (fun _ hy => (a.e i).map_target hy)
    have e : Continuous (fun A : Matrix ι ι ℂ => A j k) := continuous_id.matrix_elem j k
    exact (a.cutoffs.continuous i).sqrt.continuousAt.smul
      (e.continuousAt.comp (u.continuousAt ((a.e i).open_target.mem_nhds hx)))
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@a.cutoffs.support i x) hx)]
      with y hy
    simp only [frameCoeff, show a.cutoffs.w i y = 0 from hy, Real.sqrt_zero, zero_smul]

namespace Positive

/-- The vector of weighted, normalized matrix entries in all charts. -/
def frame (hp : G.Positive) (T : a.Form) : C(X, EuclideanSpace ℂ (κ × ι × ι)) where
  toFun x := WithLp.toLp 2 (fun p => frameCoeff G T p.1 p.2.1 p.2.2 x)
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => continuous_frameCoeff hp T p.1 p.2.1 p.2.2)

theorem frame_apply (T : a.Form) (x : X) (i : κ) (j k : ι) :
    hp.frame T x (i,j,k) =
      let y := (a.e i).symm x
      let B := normalizer (G.coeff i y)
      Real.sqrt (a.cutoffs.w i x) • (B * T.coeff i y * Bᴴ) j k := rfl

theorem frame_norm_sq (T : a.Form) (x : X) :
    ‖hp.frame T x‖ ^ 2 = G.pair T T x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc
    _ = ∑ i, a.cutoffs.w i x * G.pair T T x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [frame_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (a.cutoffs_nonneg i x), ← Finset.mul_sum]
      by_cases hx : x ∈ (a.e i).target
      · have hy := (a.e i).map_target hx
        rw [normalizer_pair (hp i _ hy) (T.herm i _ hy), ← G.pair_chart T T hy,
          (a.e i).right_inv hx]
      · rw [image_eq_zero_of_notMem_tsupport (mt (@a.cutoffs.support i x) hx), zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, a.cutoffs.one, one_mul]

theorem frame_test_linear (z w : a.Test4) (s t : ℝ) :
    hp.frame (testHess (s • z + t • w)) =
      s • hp.frame (testHess z) + t • hp.frame (testHess w) := by
  refine ContinuousMap.ext fun x => PiLp.ext ?_
  rintro ⟨i,j,k⟩
  simp only [_root_.add_apply, _root_.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, frame_apply]
  by_cases hx : x ∈ (a.e i).target
  · simp only [testHess_linear z w s t ((a.e i).map_target hx),
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_add]
    rw [smul_comm s, smul_comm t]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@a.cutoffs.support i x) hx)]

/-- A real-linear realization of the complex Hessian, with its metric norm. -/
def frame_test (hp : G.Positive) : a.Test4 →ₗ[ℝ] C(X, EuclideanSpace ℂ (κ × ι × ι)) where
  toFun z := hp.frame (testHess z)
  map_add' z w := by simpa only [one_smul] using hp.frame_test_linear z w 1 1
  map_smul' t z := by
    have h := hp.frame_test_linear z z t 0
    rw [zero_smul, add_zero] at h
    erw [zero_smul ℝ (hp.frame (testHess z)), add_zero] at h
    exact h

end Positive
end Kahler.ComplexCover.Form
