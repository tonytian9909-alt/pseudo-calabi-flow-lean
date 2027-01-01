module

public import PCF.W1pEstimate.Evolution.CoverEstimate
public import PCF.W1pEstimate.Evolution.Uniform
import Mathlib.Tactic.Linarith

/-! # A small-density bound uniform in the time interval

Translation preserves the velocity normalization and both spatial
equations. On each interval of length ε we use only the open-interval
hypotheses and wait ε/2. The right endpoint is never evaluated.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Set

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} {f : CoverPath b} {r t m : ℝ} {I J : Set ℝ}

def translate (f : CoverPath b) (r : ℝ) : CoverPath b where
  u j := f.u (r+j)
  φ j := f.φ (r+j)
  P j := f.P (r+j)
  represents j := f.represents (r+j)
  pressure j := f.pressure (r+j)

theorem Joint.translate (h : f.Joint I) (hr : MapsTo (r + ·) J I) :
    (f.translate r).Joint J := by
  intro i
  have d : ContDiffOn ℝ 4 (fun z : ℝ × (Fin n → ℂ) => (r+z.1,z.2))
      (J ×ˢ (a.e i).source) :=
    (contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd
  exact (h i).comp d fun _ hz => ⟨hr hz.1,hz.2⟩

def At.translate (h : f.At (r+t) m) : (f.translate r).At t m where
  offset := h.offset
  flow x := by
    have v := (h.flow x).comp t ((hasDerivAt_id' t).const_add r)
    rw [mul_one] at v
    exact v
  pressure := h.pressure
  poisson := h.poisson

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (b.energyFamily w ν))
  (hs : UniformMovingSobolev n (b.energyFamily w ν))

include hp hs

/-- Both metrics have a single bound chosen before the start time, the
duration and the solution. The smallness threshold is also independent
of the waiting time. -/
theorem uniform_small_interior {q : ℝ} (hq : 0 < q) (m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℝ,
      ∀ s T : ℝ, ∀ f : CoverPath b, f.Joint (Ioo s (s+T)) →
      (∀ j ∈ Ioo s (s+T), Nonempty (f.At j m)) →
      (∀ j ∈ Ioo s (s+T), ∀ x, |f.F j x| ≤ δ) → ∀ t ∈ Ico (s+ε) (s+T),
        sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ L ∧
        sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ L := by
  obtain ⟨δ, hd, hd₁, est⟩ := uniform_small_on_cover w ν hp hs hq m
  refine ⟨δ, hd, hd₁, fun ε he => ?_⟩
  obtain ⟨L, hL⟩ := est ε (ε/2) (half_pos he)
  refine ⟨L, ?_⟩
  intro s T f d flow small t ht
  obtain ⟨r, hl, hr, ht'⟩ := Pressure.interior_window he ht
  have sub : MapsTo (r + ·) (Ioo 0 ε) (Ioo s (s+T)) := by
    intro j hj
    exact Ioo_subset_Ioo hl hr ⟨lt_add_of_pos_right _ hj.1, add_lt_add_right hj.2 _⟩
  have time : t-r ∈ Ico (ε/2) ε := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have h := hL (f.translate r) (d.translate sub)
    (fun j hj => (flow (r+j) (sub hj)).map At.translate)
    (fun j hj => small (r+j) (sub hj)) (t-r) time
  simpa only [translate, F, add_sub_cancel] using h

end PCF.ContinuationEstimates.CoverPath
