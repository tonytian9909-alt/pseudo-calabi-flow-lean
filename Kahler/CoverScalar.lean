module

public import Kahler.CoverAtlas
public import Kahler.CoverGradient
public import Kahler.WeightedBochner

/-! # Scalar representatives in the two normal frames

Take the opposite sign for the log-volume ratio when the moving metric
is the normal member. Keep the point chart fixed throughout each germ.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter
open PotentialChart (complexify)
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {f : M → ℝ}

theorem pull_center (f : M → ℝ) (x : M) : b.pull u f x 0 = (f x : ℂ) :=
  congrArg (complexify f) (b.param_center u x)

theorem smooth_pull {k : WithTop ℕ∞} (hk : k ≤ 4)
    (hf : ∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source) (x : M) :
    ContDiffAt ℝ k (b.pull u f x) 0 :=
  ((PotentialChart.smooth_complexify (hf (a.index x))).contDiffAt
    ((a.e _).open_source.mem_nhds (b.param_mem u x).self_of_nhds)).comp 0
      (((b.coordinates u x).coord.smooth_at.restrict_scalars ℝ).of_le hk)

theorem ratio_swap (x : M) : u.ratio b x = -b.ratio u x := by
  rw [ratio, ratio, ← Complex.neg_re, neg_sub]

theorem reverse_germ (x : M) :
    (u.frame b x).reverseLogDensity =ᶠ[𝓝 0] u.pull b (b.ratio u) x := by
  filter_upwards [u.frame_F b x] with z hz
  rw [NormalPair.reverseLogDensity_eq, hz]
  simp only [pull, complexify, Function.comp_apply, b.ratio_swap u, Complex.ofReal_neg, neg_neg]

theorem reverse_eq (x : M) : (u.frame b x).reverseLogDensity 0 = (b.ratio u x : ℂ) :=
  (b.reverse_germ u x).eq_of_nhds.trans (u.pull_center b _ x)

theorem normSq_germ {p : M → ℝ} {P : M → (ι → ℂ) → ℂ}
    (dp : ∀ i, ContDiffOn ℝ 1 (p ∘ a.e i) (a.e i).source)
    (hp : ∀ x, P x =ᶠ[𝓝 0] b.pull u p x) (x : M) :
    (b.frame u x).normSq (P x) =ᶠ[𝓝 0]
      b.pull u (fun y => ((b.frame u y).normSq (P y) 0).re) x := by
  have he (y : M) := ((b.frame u y).normSq_congr (hp y)).eq_of_nhds
  simp_rw [he]
  exact ((b.frame u x).normSq_congr (hp x)).trans (b.frame_normSq u dp x)

/-- Both the pressure and log-density tests differentiate this same weight. -/
theorem weighted_germ (K : ℝ) {p z : M → ℝ} {P Z : M → (ι → ℂ) → ℂ}
    (dp : ∀ i, ContDiffOn ℝ 1 (p ∘ a.e i) (a.e i).source)
    (hp : ∀ x, P x =ᶠ[𝓝 0] b.pull u p x)
    (hz : ∀ x, Z x =ᶠ[𝓝 0] b.pull u z x) (x : M) :
    (b.frame u x).weightedNorm K (Z x) (P x) =ᶠ[𝓝 0]
      b.pull u (fun y => Real.exp (K * (z y)^2) * ((b.frame u y).normSq (P y) 0).re) x := by
  filter_upwards [b.normSq_germ u dp hp x, hz x] with v hv he
  rw [NormalPair.weightedNorm, NormalPair.exponent, he, hv]
  simp only [pull, complexify, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_exp,
    sq]

end Kahler.ComplexCover.Potential
