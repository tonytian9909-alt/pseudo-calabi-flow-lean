module

public import Kahler.FormFrame
public import Kahler.FormHessianBound
import Mathlib.Tactic.Linarith

/-! # Real pairings in normalized frames

Polarization identifies the Hermitian contraction with the real inner
product in the fixed coefficient space. In particular the trace is the
pairing against the metric in this same space.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MatrixCalculus
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_diff_self [TopologicalSpace X] {a : ComplexCover ι κ X}
    (G T V : a.Form) (x : X) :
    G.pair (T.diff V) (T.diff V) x = G.pair T T x - 2 * G.pair T V x + G.pair V V x := by
  let g := G.coeff (a.index x) (a.point x)
  let t := T.coeff (a.index x) (a.point x)
  let v := V.coeff (a.index x) (a.point x)
  change relativePair g (t-v) (t-v) =
    relativePair g t t - 2 * relativePair g t v + relativePair g v v
  rw [relativePair_sub, relativePair_comm g (t-v) t, relativePair_comm g (t-v) v,
    relativePair_sub, relativePair_sub, relativePair_comm g v t]
  linarith only

namespace Positive
variable [Fintype κ] [MetricSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
  {G : a.Form} (hp : G.Positive)

theorem frame_diff (T V : a.Form) : hp.frame (T.diff V) = hp.frame T - hp.frame V := by
  refine ContinuousMap.ext fun x => PiLp.ext ?_
  rintro ⟨i,j,k⟩
  simp only [_root_.sub_apply, PiLp.sub_apply, frame_apply, diff, Pi.sub_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, smul_sub]

theorem frame_inner (T V : a.Form) (x : X) :
    ⟪hp.frame T x, hp.frame V x⟫ = G.pair T V x := by
  have h := hp.frame_norm_sq (T.diff V) x
  rw [hp.frame_diff, _root_.sub_apply, norm_sub_sq_real, hp.frame_norm_sq,
    hp.frame_norm_sq, pair_diff_self] at h
  linarith only [h]

theorem frame_trace (z : a.Test4) (x : X) :
    ⟪hp.frame G x, hp.frame_test z x⟫ = G.traceTest z x :=
  hp.frame_inner G (testHess z) x

end Positive
end Kahler.ComplexCover.Form
