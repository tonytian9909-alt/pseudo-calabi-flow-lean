module

public import LCMA.MixedComparison
public import LCMA.WeakEstimates
public import LCMA.SeriesComparison
import Mathlib.Tactic.Ring

/-! # From a mixed measure comparison to bounds for the solution

We use the constant Λ only on the bounded summand. The trace and
the auxiliary potential use the same η at every scale. All
statements below are independent of the chosen Poisson realization.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Topology
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- Tian–Zheng (1.7) with the mixed domination in weak form. -/
structure MixedSource (g : b.SameClass) (f : X → ℝ) (ψ : H) (A K B : ℝ) : Prop where
  constant_nn : 0 ≤ A
  trace_nn : 0 ≤ K
  mixed_nn : 0 ≤ B
  decomposition : ∃ r : X → ℝ, (∀ᵐ x ∂g.val.probability ν,
    |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|) ∧ MixedDominates ν g ψ B r

/-- The function of scale in (1.8b), with coefficients displayed. -/
def ModulusConstants.mixed (s : ModulusConstants) (Λ A K B : ℝ) (ψ : C(X, ℝ)) (t : ℝ) :=
  Λ * A * t + (K+B) * (s.T * t ^ s.η) + B * (s.C * continuousModulus ψ (t ^ (s.η / 2)))

/-- Two forms of (5.15) sufficient for the bounded and continuous
cases. No Sobolev regularity of the auxiliary potential is required. -/
structure MixedEstimates (g : b.SameClass) (s : ModulusConstants) (Λ : ℝ)
    extends WeakEstimates w ν g s where
  density_pos : 0 < Λ
  series : ∀ {u f : X → ℝ} {t A : ℝ} {v : ℕ → X → ℝ} {z : ℕ → H},
    ChartSolution ν g u f → 0 < t → 0 ≤ A → (∀ j x, 0 ≤ v j x) →
    (∀ x, Summable fun j => v j x) → (∀ x, |f x| ≤ A + ∑' j, v j x) →
    ∀ mem : ∀ j, MemLp (v j) 2 (b.probability ν),
    (∀ j, WeakApprox ν g t ((mem j).toLp (v j)) (z j)) →
    sourceError w ν g f t ≤ ENNReal.ofReal Λ * (ENNReal.ofReal (t*A) +
      ∑' j, eLpNorm (⇑(t • z j)) ∞ (b.probability ν))
  oscillation : ∀ {u f : X → ℝ} {ψ : H} {A K B l r : ℝ},
    ChartSolution ν g u f → MixedSource ν g f ψ A K B →
    (∀ᵐ x ∂b.probability ν, l ≤ ψ x ∧ ψ x ≤ r) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
      ENNReal.ofReal (Λ * A * t + (K+B) * (s.T * t ^ s.η) + B * (r-l))
  error : ∀ {u f : X → ℝ} {ψ : C(X, ℝ)} {A K B : ℝ},
    ChartSolution ν g u f → MixedSource ν g f (J ψ) A K B →
    ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (s.mixed Λ A K B ψ t)

variable {w ν} {s : ModulusConstants} {Λ A K B : ℝ} {u f : X → ℝ}

theorem SliceBounds.mixedEstimates
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : SlicePoisson g E Y} (q : SliceBounds w ν p s)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) : MixedEstimates w ν g s Λ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨q.weakEstimates, (Real.exp_pos _).trans_le (rho x), ?_, ?_, ?_⟩
  · intro u f t A v z h ht ha pos summ size mem sol
    have eq : z = fun j => l2Resolvent w ν p ht ((mem j).toLp (v j)) :=
      funext fun j => (weakApprox_iff_eq w ν p ht).mp (sol j)
    rw [eq]
    exact h.series_error w ν p ht rho ha mem pos summ size
  · intro u f ψ A K B l r h src ran t ht ht₁
    obtain ⟨y,hy⟩ := ran.exists
    obtain ⟨res,size,mix⟩ := src.decomposition
    exact h.mixed_error w ν p ht rho src.constant_nn src.trace_nn src.mixed_nn
      size mix (q.barrier t ht ht₁) (sub_nonneg.mpr (hy.1.trans hy.2))
      (essentialError_le_oscillation w ν p ht ran)
  · intro u f ψ A K B h src t ht ht₁
    obtain ⟨res,size,mix⟩ := src.decomposition
    exact h.mixed_error w ν p ht rho src.constant_nn src.trace_nn src.mixed_nn
      size mix (q.barrier t ht ht₁)
      (mul_nonneg s.approximation_pos.le (continuousModulus_nonneg ψ _))
      (q.upper.error ht s.approximation_pos.le ht₁ ψ)

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- The mixed potential occurs only through its increments. -/
theorem ModulusConstants.mixed_limit (s : ModulusConstants) (Λ A K B : ℝ) (ψ : C(X, ℝ)) :
    Tendsto (s.mixed Λ A K B ψ) (𝓝[>] 0) (𝓝 0) := by
  have pow {r : ℝ} (hr : 0 < r) :
      Tendsto (fun t : ℝ => t ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) r (.inr hr.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have x := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0)))
  have osc := (continuousModulus_continuousAt ψ).tendsto.comp (pow (half_pos s.eta_pos))
  unfold mixed
  simpa only [continuousModulus_zero, mul_zero, add_zero, Function.comp_def, id_eq] using!
    (((x.const_mul (Λ*A)).add (((pow s.eta_pos).const_mul s.T).const_mul (K+B))).add
      ((osc.const_mul s.C).const_mul B))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
/-- Taking d^α as the resolvent scale yields the background radius
d^(αη/2) on the auxiliary potential. -/
theorem ModulusConstants.mixed_scale (s : ModulusConstants) (Λ A K B : ℝ) (ψ : C(X, ℝ))
    {d : ℝ} (hd : 0 ≤ d) :
    s.mixed Λ A K B ψ (d ^ s.α) =
      Λ * A * d ^ s.α + (K+B) * (s.T * d ^ (s.α * s.η)) +
        B * (s.C * continuousModulus ψ (d ^ (s.α * s.η / 2))) := by
  rw [mixed, ← Real.rpow_mul hd, ← Real.rpow_mul hd, ← mul_div_assoc]

namespace MixedEstimates
variable (q : MixedEstimates w ν g s Λ) (h : ChartSolution ν g u f)
include q h

/-- (1.8a) in extended norms, with an arbitrary essential range for ψ. -/
theorem bounded {ψ : H} {l r : ℝ} (src : MixedSource ν g f ψ A K B)
    (ran : ∀ᵐ x ∂b.probability ν, l ≤ ψ x ∧ ψ x ≤ r) :
    eLpNorm u ∞ (b.probability ν) ≤ ENNReal.ofReal
      ((1 + s.D) * (Λ * A + (K+B) * s.T + B * (r-l))) := by
  have e := q.oscillation h src ran 1 one_pos le_rfl
  rw [mul_one,Real.one_rpow,mul_one] at e
  rw [ENNReal.ofReal_mul (add_nonneg zero_le_one s.smoothing_nn)]
  exact (q.solution h).bounded.2.trans (mul_le_mul_of_nonneg_left e zero_le)

/-- (1.8b) is the estimate `error`. Here is (1.8c), including
existence of the continuous representative of u. -/
theorem modulus {ψ : C(X, ℝ)} (src : MixedSource ν g f (J ψ) A K B) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      continuousModulus v d ≤ (2 + s.D) *
        (Λ * A * d ^ s.α + (K+B) * (s.T * d ^ (s.α * s.η)) +
          B * (s.C * continuousModulus ψ (d ^ (s.α * s.η / 2)))) := by
  have nn (t : ℝ) (ht : 0 < t) (_ : t ≤ 1) : 0 ≤ s.mixed Λ A K B ψ t :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg q.density_pos.le src.constant_nn) ht.le)
      (mul_nonneg (add_nonneg src.trace_nn src.mixed_nn)
        (mul_nonneg s.trace_nn (Real.rpow_nonneg ht.le _))))
      (mul_nonneg src.mixed_nn (mul_nonneg s.approximation_pos.le (continuousModulus_nonneg ψ _)))
  obtain ⟨v,ae,cap⟩ := (q.solution h).continuous_of_bound w ν
    (s.mixed_limit Λ A K B ψ) nn (q.error h src)
  exact ⟨v,ae,fun d hd hd₁ => by simpa only [s.mixed_scale Λ A K B ψ hd.le] using cap d hd hd₁⟩

/-- A Hölder auxiliary potential gives exponent αηγ/2, with the
original trace exponent and no smallness assumption on the source. -/
theorem holder {ψ : C(X, ℝ)} (src : MixedSource ν g f (J ψ) A K B)
    {γ M : ℝ} (hg : 0 < γ) (le : γ ≤ 1) (hm : 0 ≤ M) (semi : HolderBound γ M ψ) :
    HolderRepresentative ν b u (s.α * s.η * γ / 2)
      ((1 + s.D) * (Λ*A + (K+B)*s.T + B*(s.C*M))) := by
  have l := q.density_pos.le
  have a₀ := src.constant_nn
  have k := src.trace_nn
  have m := src.mixed_nn
  have c := s.approximation_pos.le
  have z := s.trace_nn
  let σ := s.η / 2 * γ
  have hs : 0 < σ := mul_pos (half_pos s.eta_pos) hg
  have se : σ ≤ s.η :=
    (mul_le_of_le_one_right (half_pos s.eta_pos).le le).trans (half_le_self s.eta_pos.le)
  rw [show s.α * s.η * γ / 2 = s.α * σ by unfold σ; ring]
  apply (q.solution h).power _ _ hs (by positivity)
  intro t ht ht₁
  refine (q.error h src t ht ht₁).trans (ENNReal.ofReal_le_ofReal ?_)
  have gain := Real.rpow_le_rpow_of_exponent_ge ht ht₁ se
  have lt := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (se.trans s.eta_lt.le)
  rw [Real.rpow_one] at lt
  have osc : continuousModulus ψ (t ^ (s.η / 2)) ≤ M * t ^ σ := by
    rw [show t ^ σ = (t ^ (s.η / 2)) ^ γ from Real.rpow_mul ht.le _ _]
    exact continuousModulus_le ψ (by positivity) fun x y d => (semi x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg d hg.le) hm)
  rw [add_mul,add_mul (Λ*A),mul_assoc (K+B),mul_assoc B,mul_assoc s.C,ModulusConstants.mixed]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left lt (mul_nonneg l a₀))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gain z) (add_nonneg k m)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left osc c) m)

/-- (1.6a) and (1.6b) use a common approximation problem, also when
both terms occur simultaneously. -/
theorem pointwise_error (ha : 0 ≤ A) (hk : 0 ≤ K)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    sourceError w ν g f t ≤ ENNReal.ofReal (Λ * A * t + K * (s.T * t ^ s.η)) := by
  have src : MixedSource ν g f (0 : H) A K 0 := by
    refine ⟨ha,hk,le_rfl,0,?_,integrable_zero _ _ _,?_⟩
    · simpa using size
    · intro ξ _
      simp
  have ran : ∀ᵐ x ∂b.probability ν, (0:ℝ) ≤ (0 : H) x ∧ (0 : H) x ≤ 0 := by
    simp
  simpa using q.oscillation h src ran t ht ht₁

theorem bounded_source (hk : 0 ≤ K) (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K) :
    HolderRepresentative ν b u s.α ((1+s.D) * (Λ*K)) := by
  have sol := (q.solution h).power 1 (Λ*K) one_pos (mul_nonneg q.density_pos.le hk)
    (fun _ ht ht₁ => by
      simpa using q.pointwise_error h hk (K := 0) le_rfl (by simpa using size) ht ht₁)
  simpa only [mul_one] using sol

theorem trace_source (hk : 0 ≤ K)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w) :
    HolderRepresentative ν b u (s.α * s.η) ((1+s.D) * (K*s.T)) := by
  exact (q.solution h).power s.η (K*s.T) s.eta_pos (mul_nonneg hk s.trace_nn)
    (fun _ ht ht₁ => by
      simpa only [mul_zero, zero_mul, zero_add, mul_assoc] using
        q.pointwise_error h (A := 0) le_rfl hk (by simpa using size) ht ht₁)

end MixedEstimates
end LCMA
