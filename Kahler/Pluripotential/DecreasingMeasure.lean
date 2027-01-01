module

public import Kahler.Pluripotential.DecreasingTests
public import Kahler.WeakProbabilityLimit
public import Kahler.SegmentMeanBound
public import Kahler.Pluripotential.DecreasingEnergy
import Kahler.CoverPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The weak limit of top powers along bounded decreasing potentials

Compare the energies of two segments with the same base. The unknown
mean of the base cancels. At fixed t the energies have limits independent
of approximation, and the error tends to zero uniformly as t decreases.
Uniform convergence of the potentials is never used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [CompactSpace X] [Nonempty X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    {a : ComplexCover ι κ X} {b : a.Potential} {f : X → ℝ}
    {u v : ℕ → a.Potential} {φ ψ : ℕ → X → ℝ}
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

variable {p q : a.Potential} {P Q : X → ℝ} {r M t : ℝ}

private def value (b u p : a.Potential) (φ P : X → ℝ) (t : ℝ) :=
  b.aubinMabuchi ν (u.segment p t) ((1-t) • φ + t • P)

private theorem variation_bound {y : a.Potential} {z : X → ℝ}
    (hy : b.Represents y z) (hp : b.Represents p P) (hq : b.Represents q Q)
    (ht : t ∈ Ioo (0:ℝ) 1) (g : a.Test4) (eq : ∀ x, P x - Q x = r * g.val x)
    (hP : ∀ x, P x - z x ∈ Icc 0 M) (hQ : ∀ x, Q x - z x ∈ Icc 0 M) :
    |(value ν b y p z P t - value ν b y q z Q t) / t -
      r * (∫ x, g.val x ∂y.probability ν)| ≤ 2 * ((1-(1-t)^Fintype.card ι) * M) := by
  have bound (F : X → ℝ) (c : Continuous F) :
      Integrable (fun x => F x - z x) (y.probability ν) :=
    (c.sub (a.continuous_test hy.twice)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sub : (∫ x, P x - z x ∂y.probability ν) - (∫ x, Q x - z x ∂y.probability ν) =
      r * (∫ x, g.val x ∂y.probability ν) := by
    rw [← integral_sub (bound P (a.continuous_test hp.twice))
      (bound Q (a.continuous_test hq.twice)), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (sub_sub_sub_cancel_right _ _ _).trans (eq x))
  have s₁ := hy.aubinMabuchi_segment_bound a.cutoffs ν hp ht (fun x => (hP x).1) (fun x => (hP x).2)
  have s₂ := hy.aubinMabuchi_segment_bound a.cutoffs ν hq ht (fun x => (hQ x).1) (fun x => (hQ x).2)
  unfold value
  rw [sub_div] at s₁ s₂
  rw [← sub,sub_div,← sub_sub_sub_cancel_right (_ / t) (_ / t) (b.aubinMabuchi ν y z / t),
    sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add s₁ s₂)

theorem DecreasesTo.test_cauchy (h : b.DecreasesTo f u φ) (k : b.DecreasesTo f v ψ)
    (lower : ∃ L : ℝ, ∀ x, L ≤ f x) (g : a.Test4) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N,
      |(∫ x, g.val x ∂(u j).probability ν) - ∫ x, g.val x ∂(v l).probability ν| ≤ ε := by
  obtain ⟨p,q,P,Q,r,M,hp,hq,hr,eq,cap⟩ := h.common_tests k lower g
  let δ := r * ε / 4
  have hd : 0 < δ := div_pos (mul_pos hr he) (by norm_num)
  let error (t : ℝ) := 2 * ((1-(1-t)^Fintype.card ι) * M)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), error t < δ := by
    have ct : Continuous error := by unfold error; fun_prop
    exact ((ct.tendsto 0).eventually
      (gt_mem_nhds (show error 0 < δ by simpa [error] using hd))).filter_mono nhdsWithin_le_nhds
  have inside : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,herr⟩ := (inside.and ev).exists
  have ht' := Ioo_subset_Icc_self ht
  have common {z : a.Potential} {Z : X → ℝ} (hz : b.Represents z Z) :
      ∃ E : ℝ, Tendsto (fun i => value ν b (u i) z (φ i) Z t) atTop (𝓝 E) ∧
        Tendsto (fun i => value ν b (v i) z (ψ i) Z t) atTop (𝓝 E) :=
    h.common_segment_energy ν k lower ht' (a.continuous_test hz.twice)
      (fun i => (h.represents i).between hz ht') (fun i => (k.represents i).between hz ht')
  obtain ⟨_,p₁,p₂⟩ := common hp
  obtain ⟨_,q₁,q₂⟩ := common hq
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((Metric.tendsto_nhds.mp ((p₁.sub q₁).div_const t)) δ hd).and
      ((Metric.tendsto_nhds.mp ((p₂.sub q₂).div_const t)) δ hd))
  refine ⟨N,fun j hj l hl => ?_⟩
  have hj' := (hN j hj).1
  have hl' := (hN l hl).2
  simp only [Real.dist_eq] at hj' hl'
  have a₁ := variation_bound ν (h.represents j) hp hq ht g eq (fun x => (cap j x).1)
    (fun x => (cap j x).2.1)
  have a₂ := variation_bound ν (k.represents l) hp hq ht g eq (fun x => (cap l x).2.2.1)
    (fun x => (cap l x).2.2.2)
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,mul_sub,abs_le]
  unfold error at herr
  unfold δ at hj' hl' herr
  constructor <;> linarith only [abs_lt.mp hj',abs_lt.mp hl',abs_le.mp a₁,abs_le.mp a₂,herr]

/-- For every common lower bound and a nonempty class of decreasing
approximations, the top powers converge to a unique probability.
The limiting potential need not be continuous. -/
theorem decreasing_probability (lower : ∃ L : ℝ, ∀ x, L ≤ f x)
    (approx : ∃ u φ, b.DecreasesTo f u φ) :
    ∃ m : Measure X, IsProbabilityMeasure m ∧
      ∀ u φ, b.DecreasesTo f u φ → ∀ ξ : C(X,ℝ),
        Tendsto (fun j => ∫ x, ξ x ∂(u j).probability ν) atTop (𝓝 (∫ x, ξ x ∂m)) := by
  let I := {z : (ℕ → a.Potential) × (ℕ → X → ℝ) // b.DecreasesTo f z.1 z.2}
  obtain ⟨u₀,φ₀,h₀⟩ := approx
  have : Nonempty I := ⟨⟨(u₀,φ₀),h₀⟩⟩
  let m (i : I) (j : ℕ) := (i.val.1 j).probability ν
  obtain ⟨ρ,mass,limit⟩ := weakProbabilityLimit m (fun _ _ => inferInstance)
    a.denseRange_test4 (by
      rintro ξ ⟨g,rfl⟩ i j
      exact i.property.test_cauchy ν j.property lower g)
  exact ⟨ρ,mass,fun u φ h => limit ⟨(u,φ),h⟩⟩

end Kahler.ComplexCover.Potential
