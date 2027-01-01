module

public import Kahler.UpperTest
public import Kahler.ExponentialIntegrability

/-! # Comparing alpha invariants by an upper bound on the forms -/
@[expose] public section
namespace Kahler
open scoped ComplexOrder
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {θ η : κ → (ι → ℂ) → Matrix ι ι ℂ}
  {u : M → ℝ} {B : ℝ}

theorem ComplexCover.UpperTest.mono (h : a.UpperTest θ u)
    (bound : ∀ i y, y ∈ (a.e i).source → (η i y - θ i y).PosSemidef) :
    a.UpperTest η u := by
  intro i y hy f hf eq le
  simpa only [← add_assoc, sub_add_cancel] using
    (bound i y hy).add (h i y hy f hf eq le)

theorem ComplexCover.UpperTest.compare (h : a.UpperTest θ u) (hB : 0 < B)
    (bound : ∀ i y, y ∈ (a.e i).source → ((B : ℂ) • η i y - θ i y).PosSemidef) :
    a.UpperTest η (fun x => B⁻¹ * u x) := by
  have g := h.mono (η := fun i y => (B : ℂ) • η i y) bound
  simpa only [Complex.coe_smul, inv_smul_smul₀ hB.ne'] using g.scale (inv_pos.mpr hB)

variable {μ : (M → ℝ) → ℝ}

/-- If θ ≤ Bη then the same integral constant works at exponent ε/B.
The functional always integrates against the original volume. -/
theorem AlphaInvariant.compare (h : AlphaInvariant μ (a.UpperTest η)) (hB : 0 < B)
    (bound : ∀ i y, y ∈ (a.e i).source → ((B : ℂ) • η i y - θ i y).PosSemidef) :
    AlphaInvariant μ (a.UpperTest θ) := by
  obtain ⟨ε,C,hε,hC,est⟩ := h
  refine ⟨ε/B,C,div_pos hε hB,hC,fun u hu cont top => ?_⟩
  have z : IsGreatest (range fun x => B⁻¹ * u x) 0 := by
    obtain ⟨x,hx⟩ := top.1
    refine ⟨⟨x, by simp only [hx, mul_zero]⟩, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hB).le (top.2 (mem_range_self y))
  simpa only [div_eq_mul_inv, neg_mul, mul_assoc] using
    est _ (hu.compare hB bound) (continuous_const.mul cont) z

end Kahler
