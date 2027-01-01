module

public import Kahler.ManifoldSmoothing
public import PCF.W1pEstimate.MetricFamily
public import PCF.W1pEstimate.Evolution.PressureSobolev
import Mathlib.Tactic.Linarith

/-! # Applying the pressure tests to the criterion

The geometric realization supplies tests, volume and norm identifications.
It does not supply the weighted conclusion of Lemma 4.14.
-/
@[expose] public section
namespace PCF.ContinuationEstimates
open MeasureTheory Set
variable {H X : Type*} [MeasurableSpace X] [MetricSpace X]
  {d : Equation H X} {a : Norms H d.n}

/-- The constants and family of tests at one chosen smoothing scale.
The start of each test window lies strictly inside the solution domain. -/
def WindowTests (d : Equation H X) (slice : H → Pressure.Slice X)
    (b : Pressure.Parameters) (w : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ k : Pressure.Costs,
    ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ interior I →
      (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ b.B) →
      (∀ t ∈ Ico s (s+L), Near w b.allowance (d.P (φ t))) →
      ∃ u, Pressure.Tests b k w r s L (slice ∘ φ) (d.P ∘ φ) u

/-- An all-scales construction can still use the original modulus. -/
theorem WindowTests.of_all_scales {slice : H → Pressure.Slice X} {b : Pressure.Parameters}
    {ρ : ℝ} (hρ : 0 < ρ)
    (all : ∀ w, Modulus w → ∀ r ∈ Ioo 0 ρ, w r ≤ b.allowance → WindowTests d slice b w r)
    (w : ℝ → ℝ) (hw : Modulus w) :
    ∃ z : Kahler.SmoothingScale w b.allowance, WindowTests d slice b z.W z.r := by
  obtain ⟨z, _, hr⟩ := Kahler.SmoothingScale.exists_original hw b.allowance_pos hρ
  exact ⟨z, all z.W z.mod z.r ⟨z.pos, hr⟩ z.small⟩

open scoped Manifold ContDiff in
/-- Alternative to uniform estimates at every radius. Fix the seminorm and
the allowance before choosing w. One scale suffices for all time windows. -/
theorem WindowTests.of_partition {slice : H → Pressure.Slice X} {b : Pressure.Parameters}
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [CompactSpace X] [ChartedSpace G X]
    (I : ModelWithCorners ℝ E G) [IsManifold I ∞ X]
    (D : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hD : D 1 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (w : ℝ → ℝ) (hw : Modulus w)
    (test : ∀ z : Kahler.SmoothingScale w b.allowance, z.r < ρ →
      z.Smooths (fun a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑a) D → WindowTests d slice b z.W z.r) :
    ∃ z : Kahler.SmoothingScale w b.allowance, WindowTests d slice b z.W z.r := by
  obtain ⟨z, hr, _, hs⟩ :=
    Kahler.SmoothingScale.of_partition I D hD b.allowance_pos hρ hw
  exact ⟨z, test z hr hs⟩

/-- The gradient in each slice is already squared. Fix all constants
before the solution and translation. An auxiliary order can depend on B. -/
structure TestedFamily (d : Equation H X) (a : Norms H d.n) where
  slice : H → Pressure.Slice X
  density : ∀ h, (slice h).F = d.F h
  norm : ∀ h, a.grad a.p h ^ a.p = Kahler.moment (slice h).μ (a.p/2) (slice h).g
  tests : ∀ B : ℝ, 0 ≤ B → ∃ b : Pressure.Parameters, b.B = B ∧ b.n = d.n ∧
    a.p ≤ 2*b.p ∧ ∀ w, Modulus w →
      ∃ z : Kahler.SmoothingScale w b.allowance, WindowTests d slice b z.W z.r

variable [CompactSpace X] [BorelSpace X]

/-- A half-length window containing t and strictly past the original
left endpoint. Its length is independent of t. -/
theorem half_window {s L t : ℝ} (ht : t ∈ Ioo s (s+L)) :
    ∃ z, Ico z (z+L/2) ⊆ Ioo s (s+L) ∧ t ∈ Ioo z (z+L/2) ∧ t-s = 2*(t-z) := by
  obtain ⟨ha, hb⟩ := ht
  refine ⟨(t+s)/2, ?_, ⟨by linarith, by linarith⟩, by ring⟩
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- No Chen–He estimate, short-time theory or extension theorem is used. -/
theorem GradientEstimates.of_tests (f : TestedFamily d a) (cmp : Comparison d a) :
    GradientEstimates d a where
  comparison := cmp
  weighted := by
    intro B hb
    obtain ⟨b, hB, _, hp, tests⟩ := f.tests B hb
    refine ⟨b.allowance, b.allowance_pos, ?_⟩
    intro w hw L hL
    obtain ⟨z, hz⟩ := tests w hw
    obtain ⟨k, hk⟩ := hz (L/2) (half_pos hL)
    refine ⟨b.γ, 2^b.γ * ((L/2)^b.γ * b.V + k.gradientBound b z.W z.r (L/2)), b.γ_pos, ?_⟩
    intro φ I sol s sub hf near t ht
    obtain ⟨r, subset, ht', eq⟩ := half_window ht
    have inside : Ico r (r+L/2) ⊆ interior I :=
      subset.trans (interior_maximal (Ioo_subset_Ico_self.trans sub) isOpen_Ioo)
    have hf' (j) (hj : j ∈ Ico r (r+L/2)) := hf j (Ioo_subset_Ico_self (subset hj))
    have near' (j) (hj : j ∈ Ico r (r+L/2)) :=
      z.near (near j (Ioo_subset_Ico_self (subset hj)))
    obtain ⟨u, h⟩ := hk φ I sol r inside (hB.symm ▸ hf') near'
    have hg := h.gradient_bound z.mod z.pos z.small (fun j hj x => by
      rw [Function.comp_apply, f.density, hB]
      exact hf' j (Ioo_subset_Ico_self hj) x) (fun j hj => near' j (Ioo_subset_Ico_self hj)) t ht'
    have ht₀ := sub_nonneg.mpr ht'.1.le
    have hv := mul_le_mul (Real.rpow_le_rpow ht₀ (by linarith [ht'.2] : t-r ≤ L/2) b.γ_pos.le)
      (h.window.volume t ht') measureReal_nonneg (Real.rpow_nonneg (half_pos hL).le _)
    rw [eq, Real.mul_rpow zero_le_two ht₀, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg zero_le_two _)
    rw [f.norm]
    have hm := Kahler.moment_lower (μ := (f.slice (φ t)).μ) (p := b.p)
      (by linarith [a.p_gt] : 0 ≤ a.p/2) (by linarith) (f.slice (φ t)).contG (f.slice (φ t)).g_nonneg
    apply (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg ht₀ b.γ)).trans
    rw [mul_add]
    exact add_le_add hv hg

/-- The inverse-trace and evolution tests share one moving measure. In a
pressure slice g is already squared. In the metric comparison the gradient
is a length, so the conversion must precede the decrease of the moment order. -/
theorem GradientEstimates.of_potentials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure X} [IsFiniteMeasure ν] {s : H → X → Kahler.NormalPair (Fin d.n) E}
    (f : TestedFamily d a) (g : MetricFamily d a ν (fun h => (f.slice h).μ) s)
    (nonneg : ∀ h, 0 ≤ a.grad a.p h)
    (grad : ∀ h, (f.slice h).g = fun x => Static.Trace.gradientAt (s h x) ^ 2) :
    GradientEstimates d a := by
  refine GradientEstimates.of_tests f (Comparison.of_potentials g nonneg ?_)
  intro h
  rw [f.norm, grad, Kahler.moment_sq (g := fun x => Static.Trace.gradientAt (s h x))
    (fun _ => Real.sqrt_nonneg _), show 2 * (a.p / 2) = a.p by ring]

end PCF.ContinuationEstimates
