module

public import LCMA.SuperPotential
public import LCMA.MixedEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Super-potential criteria for weak solutions

The test metric is induced by L¹ of the background volume. This is
independent of any path metric on Kähler potentials.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ}
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "J" => ContinuousMap.toLp 2 (μ) ℝ

namespace SuperTest
variable {t : ℝ}

open Filter Topology

def asL1 (v : SuperTest ν g) : Lp ℝ 1 (μ) :=
  ContinuousMap.toLp 1 (μ) ℝ ⟨v.test.val,a.continuous_val v.test⟩

theorem asL1_injective : Function.Injective (asL1 (ν := ν) (g := g)) := by
  intro v z e
  apply SuperTest.ext
  apply Subtype.ext
  exact funext (DFunLike.congr_fun (ContinuousMap.toLp_injective (μ) e))

instance : MetricSpace (SuperTest ν g) :=
  MetricSpace.induced asL1 asL1_injective inferInstance

theorem dist_eq (v z : SuperTest ν g) : dist v z = v.distance z := by
  change dist (asL1 v) (asL1 z) = _
  rw [dist_eq_norm,asL1,asL1,← map_sub,L1.norm_eq_integral_norm,distance]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ)
    ((⟨v.test.val,a.continuous_val v.test⟩ : C(X,ℝ)) -
      ⟨z.test.val,a.continuous_val z.test⟩)] with x hx
  rw [hx,Real.norm_eq_abs]
  rfl

theorem uniform_iff :
    UniformContinuous (fun v : SuperTest ν g => v.potential f) ↔
      Tendsto (modulus ν g f) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
    let r := min ε 1
    have hr : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨δ,hδ,bound⟩ := h r.toReal (ENNReal.toReal_pos
      (ne_of_gt (lt_min he zero_lt_one)) hr)
    filter_upwards [(eventually_lt_nhds hδ).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with s hs
    refine iSup_le fun v => iSup_le fun z => iSup_le fun hz => ?_
    have le := @bound v z (by rw [dist_eq]; exact hz.trans_lt hs)
    rw [Real.dist_eq] at le
    exact (ENNReal.ofReal_le_ofReal le.le).trans
      ((ENNReal.ofReal_toReal hr).le.trans (min_le_left _ _))
  · intro h ε he
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨δ,hδ,lt⟩ := (pos.and
      (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
    refine ⟨δ,hδ,?_⟩
    intro v z hv
    rw [dist_eq] at hv
    rw [Real.dist_eq,← ENNReal.ofReal_lt_ofReal_iff he]
    exact (le_modulus v z hv.le).trans_lt lt

variable {w : a.Partition} {s : ModulusConstants} {sol : ChartSolution ν g u f}
    (est : SolutionEstimates w ν s sol)
    (cmp : ∀ t : ℝ, 0 < t → sourceError w ν g f t ≤ modulus ν g f (2*t) ∧
      modulus ν g f (2*t) ≤ 4 * sourceError w ν g f t)

include cmp in
theorem tendsto_iff :
    Tendsto (modulus ν g f) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (sourceError w ν g f) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have d : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((continuousAt_id (x := (0:ℝ))).const_mul (2:ℝ)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos zero_lt_two ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.comp d)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (cmp t ht).1
  · intro h
    have l := (h.add h).add (h.add h)
    simp only [add_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have le : t ≤ 2*t := by rw [two_mul]; exact le_add_of_nonneg_right (le_of_lt ht)
    refine (modulus_mono le).trans ((cmp t ht).2.trans_eq ?_)
    ring

include est cmp in
theorem continuous_iff :
    (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u) ↔
      UniformContinuous (fun v : SuperTest ν g => v.potential f) := by
  rw [uniform_iff,tendsto_iff cmp]
  exact est.criterion.2.1

include est cmp in
theorem quantitative {v : C(X,ℝ)} (hv : ⇑v =ᵐ[μ] u) (ht : 0 < t) (le : t ≤ 1) :
    ENNReal.ofReal (continuousModulus v (t ^ s.α⁻¹)) ≤
      ENNReal.ofReal (2+s.D) * modulus ν g f (2*t) ∧
    modulus ν g f (2*t) ≤
      ENNReal.ofReal (4*s.C * continuousModulus v (t ^ (s.η/2))) := by
  obtain ⟨lo,hi⟩ := est.modulus v hv t ht le
  refine ⟨lo.trans (mul_le_mul_right (cmp t ht).1 _), (cmp t ht).2.trans ?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hi _

include est cmp in
theorem modulus_of_holder {v : C(X,ℝ)} (hv : ⇑v =ᵐ[μ] u) {γ M : ℝ}
    (hp : 0 < γ) (hn : 0 ≤ M) (hvγ : HolderBound γ M v) {r : ℝ} (hr : 0 < r)
    (le : r ≤ 2) :
    modulus ν g f r ≤ ENNReal.ofReal (4*s.C*M * r ^ (γ * s.η / 2)) := by
  have pos := s.eta_pos
  have cp := s.approximation_pos
  have mod : continuousModulus v ((r/2) ^ (s.η/2)) ≤ M * (r ^ (s.η/2)) ^ γ := by
    refine continuousModulus_le v (by positivity) fun x y h => (hvγ x y).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (h.trans (Real.rpow_le_rpow (by positivity) (half_le_self hr.le) (by positivity))) hp.le) hn
  have e := (quantitative est cmp hv (half_pos hr) (by linarith)).2
  rw [mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)] at e
  refine e.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show γ * s.η / 2 = s.η / 2 * γ by ring,Real.rpow_mul hr.le,mul_assoc (4*s.C)]
  exact mul_le_mul_of_nonneg_left mod (by positivity)

include est cmp in
theorem holder_of_modulus {σ A : ℝ} (hp : 0 < σ) (ha : 0 ≤ A)
    (power : ∀ r : ℝ, 0 < r → r ≤ 2 → modulus ν g f r ≤ ENNReal.ofReal (A * r ^ σ)) :
    HolderRepresentative ν b u (s.α * σ) ((1+s.D) * (A * 2 ^ σ)) := by
  refine est.power σ (A * 2 ^ σ) hp (by positivity) fun t ht le => (cmp t ht).1.trans ?_
  have h := power (2*t) (by positivity) (by linarith)
  rwa [Real.mul_rpow zero_le_two ht.le,← mul_assoc] at h

include est cmp in
/-- Corollary 5.29(iii), including the loss of exponent in each direction. -/
theorem holder_iff (hb : b.Smooth) (hg : g.val.Smooth) :
    (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
    ∃ σ A : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 ≤ A ∧ HolderBound σ A
      (fun v : SuperTest ν g => v.potential f) := by
  constructor
  · rintro ⟨v,hv,γ,M,hp,le,hn,cap⟩
    let σ := γ * s.η / 2
    have he := s.eta_pos
    have hl := s.eta_lt
    have cp := s.approximation_pos
    have sp : 0 < σ := by unfold σ; positivity
    have sl : σ ≤ 1 := by unfold σ; nlinarith
    refine ⟨σ,max (4*s.C*M) (2*‖v‖),sp,sl,le_max_of_le_left (by positivity),?_⟩
    intro v₁ v₂
    rcases eq_or_ne v₁ v₂ with rfl | ne
    · simp [Real.zero_rpow sp.ne']
    have d := dist_pos.mpr ne
    rcases le_or_gt (dist v₁ v₂) 2 with small|large
    · have bound := (le_modulus (f := f) v₁ v₂ (dist_eq v₁ v₂).ge).trans
        (modulus_of_holder est cmp hv hp hn cap d small)
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg d.le _))
    have sup (z : SuperTest ν g) : |z.potential f| ≤ ‖v‖ := by
      rw [potential_eq hb hg sol]
      apply SmoothProbability.abs_avg_le
      filter_upwards [sol.data_ae ν,hv] with x hx heq
      rw [hx,← heq]
      exact v.norm_coe_le_norm x
    refine (abs_sub _ _).trans ((add_le_add (sup v₁) (sup v₂)).trans ?_)
    rw [← two_mul]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (le_max_of_le_right (by positivity)) (Real.one_le_rpow (by linarith) sp.le))
  · rintro ⟨σ,A,hp,le,ha,bound⟩
    have power : ∀ r : ℝ, 0 < r → r ≤ 2 → modulus ν g f r ≤ ENNReal.ofReal (A*r^σ) := by
      intro r hr _
      refine iSup_le fun v => iSup_le fun z => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
      exact (bound v z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg ((dist_eq v z).le.trans h) hp.le) ha)
    obtain ⟨v,hv,_,hc⟩ := holder_of_modulus est cmp hp ha power
    have hα := s.pos
    have hd := s.smoothing_nn
    exact ⟨v,hv,_,_,mul_pos hα hp,(mul_le_of_le_one_right hα.le le).trans s.lt.le,
      by positivity,hc⟩

include est in
theorem bounded_iff {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : SlicePoisson g E Y)
    (hb : b.Smooth) (hg : g.val.Smooth) (reg : SmoothElliptic g) :
    ((⨆ v : SuperTest ν g, ENNReal.ofReal |v.potential f|) < ∞ ↔ eLpNorm u ∞ (μ) < ∞) ∧
    (eLpNorm u ∞ (μ) < ∞ ↔ sourceError w ν g f 1 < ∞) :=
  ⟨by rw [norm_identity w p hb hg reg sol], est.criterion.1⟩

include est cmp in
/-- Power decay is required only near zero. The exponent can be chosen
at most one, even if a faster input rate is available. -/
theorem holder_iff_error (hb : b.Smooth) (hg : g.val.Smooth) :
    (∃ σ A : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 ≤ A ∧ HolderBound σ A
      (fun v : SuperTest ν g => v.potential f)) ↔
    ∃ σ A : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 ≤ A ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, sourceError w ν g f t ≤ ENNReal.ofReal (A * t ^ σ) := by
  rw [← holder_iff est cmp hb hg, est.criterion.2.2]
  constructor
  · rintro ⟨σ,A,hσ,hA,cap⟩
    refine ⟨min σ 1,A,lt_min hσ one_pos,min_le_right _ _,hA,?_⟩
    filter_upwards [cap,self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht hp hl
    exact ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (show 0 < t from hp) hl.le (min_le_left _ _)) hA))
  · rintro ⟨σ,A,hσ,_,hA,cap⟩
    exact ⟨σ,A,hσ,hA,cap⟩

include cmp in
theorem mixed {Λ A K B : ℝ} {ψ : C(X,ℝ)} (e : MixedEstimates w ν g s Λ)
    (h : ChartSolution ν g u f) (src : MixedSource ν g f (J ψ) A K B)
    (ht : 0 < t) (le : t ≤ 1) :
    modulus ν g f (2*t) ≤ 4 * ENNReal.ofReal (s.mixed Λ A K B ψ t) :=
  (cmp t ht).2.trans (mul_le_mul_right (e.error h src t ht le) _)

end SuperTest
end LCMA
