module

public import Kahler.CoverScalar
public import PCF.W1pEstimate.Evolution.SmallDensity
public import PCF.W1pEstimate.Static.CoverMetric

/-! # One spatial slice for both branches of Cheng–Tian §4

Start with two positive local potentials and a chartwise C¹ pressure.
The small-density slice uses gradient lengths. Its pressure slice squares
the lengths, and the moving normal frame computes exactly those squares.
Neither a time derivative nor a bound on F is used here.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Static.Trace
open scoped Topology

variable {n : ℕ} {M κ : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  (b u : a.Potential) {P : M → ℝ}

namespace Static.Trace

/-- The two signs of the log ratio occur in different normal frames.
The same moving gradient is obtained from both. -/
theorem gradientAt_sq (x : M) :
    gradientAt (b.frame u x) ^ 2 =
      ((u.frame b x).normSq (u.frame b x).reverseLogDensity 0).re := by
  have h := u.frame_normSq_swap_of_germ b
    (fun i => (b.smooth_ratio u i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) x
    (b.reverse_germ u x) (b.frame_F u x)
  refine (Real.sq_sqrt ?_).trans h.symm
  exact h ▸ (u.frame b x).normSq_nonneg _

theorem continuous_gradientAt : Continuous (fun x => gradientAt (b.frame u x)) := by
  have h := u.continuous_frame_normSq b
    (fun i => (b.smooth_ratio u i).of_le (by norm_num))
  refine h.sqrt.congr fun x => ?_
  rw [← ((u.frame b x).normSq_congr (b.reverse_germ u x)).eq_of_nhds,
    ← gradientAt_sq, Real.sqrt_sq (show 0 ≤ gradientAt _ from Real.sqrt_nonneg _)]

end Static.Trace

namespace Pressure

def coverFrame (P : M → ℝ) : DensityFrame (Fin n) M (Fin n → ℂ) :=
  ⟨u.frame b, u.pull b P⟩

end Pressure

namespace SmallF
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Countable κ]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (dP : ∀ i, ContDiffOn ℝ 1 (P ∘ a.e i) (a.e i).source)

def coverSlice : Slice M where
  μ := u.volume ν
  finite := u.volume_finite ν
  F := b.ratio u
  gradF x := gradientAt (b.frame u x)
  gradP x := Real.sqrt ((u.frame b x).normSq (u.pull b P x) 0).re
  tr x := traceAt (b.frame u x)
  contF := b.continuous_ratio u
  contGradF := continuous_gradientAt b u
  contGradP := (u.continuous_frame_normSq b dP).sqrt
  contTr := b.continuous_frame_T u
  gradF_nonneg _ := Real.sqrt_nonneg _
  gradP_nonneg _ := Real.sqrt_nonneg _
  tr_nonneg x := (u.frame b x).referenceTrace_nonneg.trans_eq (b.frame_T_swap u x).symm

theorem coverSlice_represents :
    (Pressure.coverFrame b u P).Represents (coverSlice b u ν dP).pressureSlice := by
  refine ⟨funext fun x => ?_, gradientAt_sq b u, fun x => ?_, fun x => ?_⟩
  · change b.ratio u x = ((u.frame b x).reverseLogDensity 0).re
    rw [b.reverse_eq u x, Complex.ofReal_re]
  · exact Real.sq_sqrt ((u.frame b x).normSq_nonneg (u.pull b P x))
  · exact congrArg (1 + ·) (b.frame_T_swap u x)

variable {b u} {φ : M → ℝ} {p : ℝ} {g : Geometry n p}

theorem TraceSlice.of_cover (h : b.Represents u φ) (ha : ∀ x, |φ x| ≤ g.phi)
    (hr : ∀ x i j, -g.B ≤ (b.frame u x).R i j) :
    TraceSlice g (coverSlice b u ν dP) (b.frame u) := by
  refine ⟨Static.densityAt_frame b u, fun _ => rfl, fun _ => rfl, ?_, hr⟩
  intro x
  change |((b.frame u x).phi 0).re| ≤ _
  rw [h.phi_eq x, Complex.ofReal_re]
  exact ha x

end SmallF
end PCF.ContinuationEstimates
