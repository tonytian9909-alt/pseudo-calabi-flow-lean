module

public import PCF.W1pEstimate.Static.Oscillation
public import Kahler.MedianDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Oscillation estimates from a density moment

In the waiting-time argument only the second moment of the volume
ratio is available. Taking a median in the moving volume leaves the
lower bound for the potential in that volume and transfers just its
upper bound to the reference volume. Once the oscillation is known,
the two pressure tests are unchanged.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.Static
open Kahler Moser MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {B c : ℝ}

theorem PotentialTests.oscillation_of_moment {a b : MovingSlice ν}
    {φ S T : X → ℝ} {n U V : ℝ} (t : PotentialTests b a n φ S T)
    (base : b.volume = ν) (hB : 0 < B) (moment : a.densityMoment 2 ≤ B)
    (fixed : Control b n (1 / (4 * B)) U) (moving : Control a n (1 / 2) V) (x y : X) :
    |φ x - φ y| ≤ U + V := by
  obtain ⟨m, left, right⟩ := median_of_density_moment (μ := a.volume) (ν := ν)
    a.continuous rfl hB moment t.fixed.continuous
  have hi := fixed t.fixed (fun z => by linarith only [t.forward z]) (m := m)
    (by rw [base]; exact left)
  have lo := moving t.moving (fun z => by linarith only [t.inverse z]) (m := -m)
    (by simpa only [Pi.neg_apply, neg_le_neg_iff] using right)
  simp only [Pi.neg_apply] at lo
  exact abs_sub_le_iff.mpr ⟨by linarith only [hi x, lo y], by linarith only [hi y, lo x]⟩

variable [ν.IsOpenPosMeasure] {H : Type*} {N : ℕ} {a : H → MovingSlice ν}

/-- The moving Poincaré and Sobolev estimates use the same density
moment bound. Their constants are fixed before the slice or test. -/
theorem uniform_control_of_moment (hp : UniformMovingPoincare a)
    (hs : UniformMovingSobolev N a) {p L α : ℝ}
    (h : 1 < p) (hB : 0 < B) (hl : 0 ≤ L) (hα : 0 < α) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ i, (a i).densityMoment p ≤ B → Control (a i) L α U := by
  obtain ⟨K, hK, pi⟩ := hp p B h hB
  obtain ⟨χ, C, hχ, hC, _, sob⟩ := hs.2 p B h hB
  refine ⟨upper K χ C L α, (Real.exp_pos _).le, fun i hi => ?_⟩
  let _ := (a i).volume_open_pos
  exact fun {_ _} => Moser.control hK hχ hC hl hα (pi i hi) (sob i hi)

/-- Static bounds on both oscillations for every slice with the same
second moment bound. The pressure need not be normalized here. -/
theorem uniform_oscillation_of_moment
    (hp : UniformMovingPoincare a) (hs : UniformMovingSobolev N a)
    (o : H) (base : (a o).volume = ν) (zero : ∀ x, (a o).F x = 0)
    (hB : 0 < B) (hc : 0 ≤ c) (R₀ : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ i, (a i).densityMoment 2 ≤ B →
      ∀ φ P S T τ, OscillationTests (a o) (a i) N c R₀ φ P S T τ →
        ∀ x y, |φ x - φ y| ≤ A ∧ |P x - P y| ≤ D := by
  have two : (1 : ℝ) < 2 := by norm_num
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨U, hu, fixed⟩ := uniform_control hp hs 0 (Nat.cast_nonneg N)
    (by positivity : 0 < 1 / (4 * B))
  obtain ⟨V, hv, moving⟩ := uniform_control_of_moment hp hs two hB (Nat.cast_nonneg N) half
  obtain ⟨W, hw, pressure⟩ := uniform_control_of_moment hp hs two hB
    (by positivity : 0 ≤ |R₀| + c * N) half
  refine ⟨U + V, 2 * (W + c * (U + V)), add_nonneg hu hv, by positivity, ?_⟩
  intro i hi φ P S T τ t
  have osc := t.potential.oscillation_of_moment base hB hi
    (fixed o (fun x => by rw [zero, abs_zero])) (moving i hi)
  exact fun x y => ⟨osc x y, pressure_oscillation t.pressure hc osc
    (fun z => (abs_sub _ _).trans (add_le_add le_rfl (t.ricci z))) t.plus t.minus
    (pressure i hi) x y⟩

end PCF.ContinuationEstimates.Static
