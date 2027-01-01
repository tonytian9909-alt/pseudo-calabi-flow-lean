module

public import Kahler.PowerRecursion
public import Kahler.MixedPowerLimit
import Kahler.PolynomialLimit
import Kahler.CoverPartition
import Mathlib.Tactic.Ring

/-! # Passing the Green recursion to a continuous limit

Values on the positive segment determine the right derivative at
zero by fixed-degree interpolation. No convergence of the spatial
derivatives of the sequence is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u : ℕ → a.Potential} {φ : ℕ → C(M,ℝ)} {f : C(M,ℝ)}

local notation "n" => Fintype.card ι

theorem exists_powerRecursion (rep : ∀ i, b.Represents (u i) (φ i))
    (lim : Tendsto φ atTop (𝓝 f)) {d : ℝ≥0∞}
    (scale : ∀ v : a.Potential, a.wedgeMeasure v.metric univ = d • v.volume ν) :
    ∃ T, b.PowerRecursion f T ∧ ∀ k (c : a.Potential) (g : C(M,ℝ)),
      Tendsto (fun i => d.toReal * c.mixedPower (u i) ν k g) atTop (𝓝 (T k c g)) := by
  choose L weak using exists_mixedPower_limit ν rep lim
  have fixed (k c) (g : C(M,ℝ)) := weak k c (fun _ => g) g tendsto_const_nhds
  refine ⟨fun k c => d.toReal • L k c,⟨?_,?_⟩,fun k c g => (fixed k c g).const_mul d.toReal⟩
  · intro c g
    have h := fixed 0 c g
    simp only [mixedPower_zero] at h
    rw [scale,integral_smul_measure,_root_.smul_apply, tendsto_nhds_unique h tendsto_const_nhds]
  · intro k _ c v ψ g p dir
    have h := hasDerivWithinAt_of_polynomial_limit
      (fun i => c.mixedPower_segment (u i) v ν (φ i - ψ) k)
      (fun i => (p.diff (rep i)).mixedPower_deriv (φ := φ i - ψ) (g := g) ν dir a.cutoffs k)
      (fun s _ => weak k (c.segment v s) (fun i => φ i - ψ) (f - ψ) (lim.sub_const ψ))
      (((fixed (k+1) c g).const_mul ((k:ℝ)+1)).sub
        ((fixed k c g).const_mul ((n:ℝ)-k)))
    simp only [_root_.smul_apply,smul_eq_mul]
    convert h.const_mul d.toReal using 1
    ring

end Kahler.ComplexCover.Potential
