module

public import Kahler.WeakCover
public import Kahler.RescalePotential

/-! # Comparison with a background that admits smooth approximation

If r b ≤ k ≤ B b, the smooth approximations from k transfer the
distributional estimate on b to all continuous b-PSH functions after
scaling them by r/B. No equation on b is needed in this argument.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ComplexOrder

variable {M : Type*} [TopologicalSpace M]

/-- Changing a family of tests by a fixed positive factor changes only
the exponent in the α-invariant. -/
theorem AlphaInvariant.of_scaled_tests {μ : (M → ℝ) → ℝ} {p q : (M → ℝ) → Prop}
    (h : AlphaInvariant μ p) {d : ℝ} (hd : 0 < d)
    (test : ∀ u, q u → Continuous u → p (fun x => d * u x)) : AlphaInvariant μ q := by
  obtain ⟨ε,C,hε,hC,est⟩ := h
  refine ⟨ε*d,C,mul_pos hε hd,hC,fun u hu cu top => ?_⟩
  have z : IsGreatest (range fun x => d * u x) 0 := by
    obtain ⟨x,hx⟩ := top.1
    refine ⟨⟨x,by simp only [hx,mul_zero]⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (top.2 (mem_range_self y))
  simpa only [neg_mul,mul_assoc] using
    est _ (test u hu cu) (continuous_const.mul cu) z

namespace ComplexCover.Potential
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

theorem WeakPSH.rescale (p : b.WeakPSH u) {c : ℝ} (hc : 0 < c) :
    (b.rescale hc).WeakPSH (fun x => c * u x) := by
  intro i
  have eq : (b.rescale hc).v i + (fun x => c * u x) ∘ a.e i =
      fun x => c * (b.v i + u ∘ a.e i) x := by
    funext x
    exact (mul_add c (b.v i x) (u (a.e i x))).symm
  rw [eq]
  refine ⟨continuousOn_const.mul (p i).cont,?_⟩
  intro v g hg compact sub nn
  simp only [mul_assoc,integral_const_mul]
  exact mul_nonneg hc.le ((p i).nonneg v g hg compact sub nn)

end ComplexCover.Potential

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {u : X → ℝ} {B r : ℝ}

/-- Test a scaled continuous k-PSH function against b by transferring
the *classical* upper tests before taking the uniform limit. -/
theorem AffineMA.compare_weak (solve : k.AffineMA) (hB : 0 < B)
    (upper : ∀ i y, y ∈ (a.e i).source → ((B : ℂ) • b.metric i y - k.metric i y).PosSemidef)
    (p : k.ContinuousPSH u) : b.WeakPSH (fun x => B⁻¹ * u x) := by
  obtain ⟨_,ψ,_,rep,lim⟩ := solve.approximate_psh p
  refine WeakPSH.of_classical_limit (f := fun n x => B⁻¹ * ψ n x) ?_ ?_
    (Real.uniformContinuous_const_mul.comp_tendstoUniformly lim)
  · exact fun n => continuousPSH_iff.mpr
      ⟨continuous_const.mul (rep n).continuousPSH.continuous,
        (rep n).upperTest.compare hB upper⟩
  · exact fun n i => contDiffOn_const.mul ((rep n).twice i)

/-- In particular an auxiliary form can supply approximation even when
no solver on the original background is among the inputs. -/
theorem AffineMA.alpha_of_comparison (solve : k.AffineMA) (hr : 0 < r) (hB : 0 < B)
    (lower : ∀ i y, y ∈ (a.e i).source → (k.metric i y - (r : ℂ) • b.metric i y).PosSemidef)
    (upper : ∀ i y, y ∈ (a.e i).source → ((B : ℂ) • b.metric i y - k.metric i y).PosSemidef)
    {μ : (X → ℝ) → ℝ} (h : AlphaInvariant μ b.WeakPSH) :
    AlphaInvariant μ (a.UpperTest b.metric) := by
  apply h.of_scaled_tests (mul_pos (inv_pos.mpr hB) hr)
  intro u hu cu
  have p : k.ContinuousPSH (fun x => r * u x) :=
    continuousPSH_iff.mpr ⟨continuous_const.mul cu,(hu.scale hr).mono lower⟩
  simpa only [mul_assoc] using solve.compare_weak hB upper p

end ComplexCover.Potential
end Kahler
