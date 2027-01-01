module

public import PCF.LCMA.MovingPoincare
public import Kahler.CoverResolvent
import Mathlib.Tactic.Linarith

/-! # From the two classical shifted problems to the tested resolvent

This version applies to the smooth potentials on the PCF branch. It
uses the same metric volume, length and moving Poincaré inequality as
the pressure and potential estimates. It does not require the complete
weak theory for nonsmooth data.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {t : ℝ} {u v : X → ℝ}

def Approx (g : b.SameClass) (t : ℝ) (u v : X → ℝ) : Prop :=
  ∀ x, v x - t * (Real.exp (b.ratio g.val x) * g.val.laplacian v x) = u x

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {g : b.SameClass}

theorem Approx.test (ht : 0 < t) (cu : Continuous u)
    (mean : (∫ x, u x ∂b.probability ν) = 0) (hv : a.Twice v) (eq : Approx g t u v) :
    WeakTest (b.energyFamily w ν g) t u v := by
  have cv := a.continuous_test hv
  have h₁ (i) : ContDiffOn ℝ 1 (v ∘ a.e i) (a.e i).source := (hv i).of_le (by norm_num)
  have d (x) : Real.exp ((b.energyFamily w ν g).F x) * g.val.laplacian v x =
      t⁻¹ * (v x - u x) := by
    rw [← eq x, sub_sub_cancel, inv_mul_cancel_left₀ ht.ne']
    rfl
  have it {f : X → ℝ} (c : Continuous f) : Integrable f (b.probability ν) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨h₁,cv,?_⟩,?_,it (cv.mul (cu.sub cv)),?_⟩
  · exact ((g.val.continuous_length h₁).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have z := g.val.mean_lap w ν hv
    rw [← b.energy_volume w ν g, MovingSlice.integral_volume] at z
    simp_rw [d] at z
    rw [integral_const_mul, integral_sub (it cv) (it cu), mean,sub_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero ht.ne')
  · change (∫ x, g.val.length v x ^ 2 ∂(b.energyFamily w ν g).volume) = _
    rw [b.energy_volume, g.val.energy_lap w ν hv, ← b.energy_volume w ν g,
      MovingSlice.integral_volume, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [mul_left_comm, d]
    ring

/-- Separate the spatial decay from the elliptic solve and the energy
test. All scales are fixed before choosing t and the potential. -/
def Decay (s : ScaleParameters) (t : ℝ) (u v : X → ℝ) : Prop :=
  ∀ M E : ℝ, (∀ x, |v x| ≤ M) → 0 ≤ E → (∀ x, |u x - v x| ≤ E) →
    ∃ O : ℝ → ℝ, OscillationRecurrence s.a s.θ s.C s.r₀ M (t⁻¹ * E) O ∧
      ∀ r : ℝ, 0 < r → r ≤ s.r₀ → ∀ x y, dist x y ≤ s.b * r ^ s.κ →
        |v x - v y| ≤ O r

/-- One choice of oscillation and distance parameters for the entire density class. -/
def UniformDecay (d : Family H X) (g : H → b.SameClass) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ s : ScaleParameters,
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ t, 0 < t → t ≤ 1 →
      ∀ u v, a.Twice u → a.Twice v → Approx (g h) t u v → Decay s t u v

/-- The remaining PDE inputs use the original slice and trace.
Each bound is uniform over every metric with the prescribed density
bound. There is no positivity, testing, or Hölder conclusion in the data. -/
structure CoverResolvent (d : Family H X) (g : H → b.SameClass) : Prop where
  solve : ∀ h t, 0 < t → t ≤ 1 → ∀ u, a.Twice u →
    ∃ v, a.Twice v ∧ Approx (g h) t u v
  trace : ∀ B : ℝ, 0 ≤ B → ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ z, a.Twice z ∧
        (∀ x, t⁻¹ * z x - Real.exp (d.F h x) * (g h).val.laplacian z x =
          Real.exp (d.F h x) * d.trace h x) ∧ (∀ x, z x ≤ C * t ^ η)
  decay : UniformDecay d g

theorem CoverResolvent.tested {d : Family H X} {p : H → b.SameClass}
    (hp : UniformMovingPoincare (b.energyFamily w ν)) (c : CoverResolvent d p)
    (density : ∀ h, b.ratio (p h).val = d.F h)
    (mean : ∀ f : X → ℝ, d.mean f = ∫ x, f x ∂b.probability ν)
    (equation : ∀ h u f, d.solves h u f → a.Twice u ∧ (p h).val.laplacian u = f) :
    ResolventFamily d (Tested (b.probability ν)) := by
  intro B hB
  obtain ⟨P,hP,test⟩ := tested_of_moving hp B
  obtain ⟨s,decay⟩ := c.decay B hB
  obtain ⟨η,C,he,hη,hc,tr⟩ := c.trace B hB
  refine ⟨{s with P := P,P_nn := hP},η,C,he,hη,hc,?_⟩
  intro h hf u f hm eq t ht ht₁
  obtain ⟨hu,lap⟩ := equation h u f eq
  obtain ⟨v,hv,app⟩ := c.solve h t ht ht₁ u hu
  obtain ⟨z,hz,shift,hbound⟩ := tr h hf t ht ht₁
  refine ⟨v,z,?_,hbound,test s (p h) ?_ t u v ?_ (decay h hf t ht ht₁ u v hu hv app)⟩
  · rw [← lap]
    exact (p h).val.compare_shifted w ν ht _ (fun _ => Real.exp_pos _) hu hv hz
      (by rw [← density]; exact app) _ shift
  · change ∀ x, |b.ratio (p h).val x| ≤ B
    rw [density]
    exact hf
  · rw [mean] at hm
    exact app.test w ν ht (a.continuous_test hu) hm hv

end PCF.LCMA
