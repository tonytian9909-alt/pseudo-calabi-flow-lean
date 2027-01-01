module

public import Kahler.EquicontinuousModulus
public import PCF.W1pEstimate.Evolution.CoverWindow
public import PCF.W1pEstimate.Evolution.Uniform
import Mathlib.Tactic.Linarith

/-! # The pressure criterion in both metrics on an open time interval

Select the tolerance before fixing a modulus. A single smoothing scale
then works on every translate and for every solution. The final bound
is independent of the total time and uses no endpoint regularity.
-/
@[expose] public section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Set

/-- A fixed length window with the left endpoint strictly inside
the domain. The excluded right endpoint may be the final time. -/
theorem Pressure.open_interior_window {s T t ε : ℝ} (he : 0 < ε)
    (ht : t ∈ Ico (s+ε) (s+T)) :
    ∃ r, Ico r (r+ε/2) ⊆ Ioo s (s+T) ∧ t ∈ Ico (r+ε/2/2) (r+ε/2) := by
  have ht' : t ∈ Ico (s+ε/2+ε/2) (s+ε/2+(T-ε/2)) :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  obtain ⟨r, hl, hr, h⟩ := interior_window (half_pos he) ht'
  exact ⟨r, fun _ hx => ⟨(lt_add_of_pos_right _ (half_pos he)).trans_le (hl.trans hx.1),
    hx.2.trans_le (by linarith only [hr])⟩, h⟩

namespace CoverPath
variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {b : a.Potential} {w : a.Partition} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {g : Pressure.Geometry n} {o : g.Order} {ω : ℝ → ℝ} {I : Set ℝ}
  {q B s t L ε : ℝ}

/-- The estimates do not depend on the values of either original
representative at the point used to center the path. -/
theorem Prepared.interior (p : Prepared w ν b g) (σ : SmoothingScale ω o.parameters.allowance)
    (sm : σ.Smooths a.val w.seminorm) (hq : 0 < q) (order : Static.traceOrder n q + 1 ≤ o.p)
    (f : CoverPath b) (op : IsOpen I) (d : f.Joint I) (sub : Ico s (s+L) ⊆ I)
    (flow : ∀ j ∈ Ioo s (s+L), Nonempty (f.At j g.R₀))
    (hf : ∀ j ∈ Ioo s (s+L), ∀ x, |f.F j x| ≤ g.b.B)
    (near : ∀ j ∈ Ioo s (s+L), Near ω o.parameters.allowance (f.P j))
    (he : 0 < ε) (ht : t ∈ Ico (s+ε) (s+L)) :
    let C := o.coverBound σ ((b.volume ν).real univ) L ε q order
    sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ C ∧
    sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ C := by
  let x₀ := Classical.arbitrary M
  have hj : t ∈ Ioo s (s+L) := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  obtain ⟨v⟩ := flow t hj
  have tests := p.charts σ x₀ op d sub flow hf
  have h := tests.cover_sobolev w sm (fun j h => by rw [center_density]; exact hf j h)
    (fun j h => (near j h).sub_const (f.P j x₀)) hq order he ht
    (p.centered_bounds x₀ v (hf t hj)).1
    (fun x => (b.frame _ x).R_lower (p.lower _ x))
  rw [center_density] at h
  simpa only [center, ComplexCover.Potential.shift_volume, ComplexCover.Potential.shift_length]
    using h

variable (w ν) (hp : UniformMovingPoincare (b.energyFamily w ν))
  (hs : UniformMovingSobolev n (b.energyFamily w ν))
include hp hs

/-- Pressure approximation at a single tolerance. No geometry, moment,
scale or test family is supplied by the solution. The two uniform
functional inequalities are inputs on the fixed energy family. -/
theorem uniform_pressure_interior (hq : 0 < q) (hB : 0 ≤ B) (m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω, Modulus ω → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ s T : ℝ, ∀ f : CoverPath b, f.Joint (Ioo s (s+T)) →
      (∀ j ∈ Ioo s (s+T), Nonempty (f.At j m)) →
      (∀ j ∈ Ioo s (s+T), ∀ x, |f.F j x| ≤ B) →
      (∀ j ∈ Ioo s (s+T), Near ω δ (f.P j)) → ∀ t ∈ Ico (s+ε) (s+T),
        sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ C ∧
        sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ C := by
  obtain ⟨g, rfl, rfl, p⟩ := prepare w ν hp hs hB m
  obtain ⟨o, order⟩ := g.exists_cover_order q
  refine ⟨o.parameters.allowance, o.parameters.allowance_pos, ?_⟩
  intro ω hw
  obtain ⟨σ, _, _, sm⟩ := w.smooths o.parameters.allowance_pos zero_lt_one hw
  intro ε he
  refine ⟨o.coverBound σ ((b.volume ν).real univ) (ε/2) (ε/2/2) q order, ?_⟩
  intro s T f d flow hf near t ht
  obtain ⟨r, sub, ht'⟩ := Pressure.open_interior_window he ht
  have inside := Ioo_subset_Ico_self.trans sub
  exact p.interior σ sm hq order f isOpen_Ioo d sub (fun j h => flow j (inside h))
    (fun j h => hf j (inside h)) (fun j h => near j (inside h)) (half_pos (half_pos he)) ht'

/-- Equicontinuity is sufficient even when the pressure gauge has
unbounded spatial constants. The Poisson equation and energy estimates
supply the oscillation bound used in constructing the common modulus. -/
theorem pressure_of_equicontinuous {T m : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (f : CoverPath b) (d : f.Joint (Ioo s (s+T)))
    (flow : ∀ j ∈ Ioo s (s+T), Nonempty (f.At j m))
    (hf : ∀ j ∈ Ioo s (s+T), ∀ x, |f.F j x| ≤ B)
    (heq : Equicontinuous (fun j : Ioo s (s+T) => f.P j.val)) (he : 0 < ε) :
    ∃ C : ℝ, ∀ t ∈ Ico (s+ε) (s+T),
      sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ C ∧
      sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ C := by
  obtain ⟨g, rfl, rfl, p⟩ := prepare w ν hp hs hB m
  have osc (j) (hj : j ∈ Ioo s (s+T)) (x y) : |f.P j x - f.P j y| ≤ g.P₀ := by
    obtain ⟨v⟩ := flow j hj
    exact (le_add_of_nonneg_right hB).trans (p.oscillation f j v (hf j hj) x y).2
  obtain ⟨ω, hw, approx⟩ := CommonModulus.of_equicontinuous (P := f.P) heq osc
  obtain ⟨δ, hd, estimate⟩ := uniform_pressure_interior w ν hp hs hq hB g.R₀
  obtain ⟨C, bound⟩ := estimate ω hw ε he
  exact ⟨C, bound s T f d flow hf (approx δ hd)⟩

end CoverPath
end PCF.ContinuationEstimates
