module

public import Kahler.Energy.CoverAubinFirstVariation
import Kahler.WeakIntegralCLM

/-! # The energy and its first variation for limits of smooth potentials

A rough state carries a uniform approximation by smooth potentials and
weak convergence of the corresponding probability volumes. The energy
is defined by a limit. Its existence, independence of approximation,
and first variation require no rates and no smoothness of the states.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Approximation at a single state, independent of any time path. -/
structure AubinLimit (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] where
  value : C(M,ℝ)
  μ : Measure M
  probability : IsProbabilityMeasure μ
  u : ℕ → a.Potential
  p : ℕ → C(M,ℝ)
  rep : ∀ n, b.Represents (u n) (p n)
  uniform : Tendsto p atTop (𝓝 value)
  weak : ∀ f : C(M,ℝ),
    Tendsto (fun n => ∫ x, f x ∂(u n).probability ν) atTop (𝓝 (∫ x, f x ∂μ))

namespace AubinLimit
attribute [instance] probability
variable [CompactSpace M] [Nonempty M] (w : a.Partition) (z y : b.AubinLimit ν)

def ofRep (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {u : a.Potential} {p : C(M,ℝ)}
    (h : b.Represents u p) : b.AubinLimit ν where
  value := p
  μ := u.probability ν
  probability := inferInstance
  u _ := u
  p _ := p
  rep _ := h
  uniform := tendsto_const_nhds
  weak _ := tendsto_const_nhds

def energy : ℝ := limUnder atTop fun n => b.aubinMabuchi ν (z.u n) (z.p n)

theorem energy_ofRep (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {u : a.Potential} {p : C(M,ℝ)}
    (h : b.Represents u p) :
    (ofRep ν h).energy = b.aubinMabuchi ν u p :=
  Tendsto.limUnder_eq tendsto_const_nhds

omit [Nonempty M] [BorelSpace M] in
private theorem integral_le (μ : Measure M) [IsProbabilityMeasure μ] (g : C(M,ℝ)) :
    ‖∫ x, g x ∂μ‖ ≤ ‖g‖ :=
  (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ g.norm_coe_le_norm)).trans
    (by rw [probReal_univ, mul_one])

theorem weak_varying {f : ℕ → C(M,ℝ)} {g : C(M,ℝ)} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => ∫ x, f n x ∂(z.u n).probability ν) atTop (𝓝 (∫ x, g x ∂z.μ)) :=
  tendsto_integral_varying_of_mass_le (μ := fun n => (z.u n).probability ν)
    (fun _ => inferInstance) (B := 1) (fun _ => le_of_eq probReal_univ) h (z.weak g)

include w

theorem tendsto_energy :
    Tendsto (fun n => b.aubinMabuchi ν (z.u n) (z.p n)) atTop (𝓝 z.energy) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp z.uniform.cauchySeq ε he
  refine ⟨N, fun m hm n hn' => lt_of_le_of_lt ?_ (hn m hm n hn')⟩
  obtain ⟨lo, hi⟩ := (z.rep n).aubinMabuchi_bounds w ν (z.rep m)
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_le.mpr ⟨(abs_le.mp (integral_le ((z.u m).probability ν) (z.p m - z.p n))).1.trans lo,
    hi.trans (abs_le.mp (integral_le ((z.u n).probability ν) (z.p m - z.p n))).2⟩

theorem bounds :
    (∫ x, (y.value - z.value) x ∂y.μ) ≤ y.energy - z.energy ∧
    y.energy - z.energy ≤ ∫ x, (y.value - z.value) x ∂z.μ := by
  have p := y.uniform.sub z.uniform
  have e := (y.tendsto_energy w).sub (z.tendsto_energy w)
  exact ⟨le_of_tendsto_of_tendsto' (y.weak_varying p) e (fun n =>
      ((z.rep n).aubinMabuchi_bounds w ν (y.rep n)).1),
    le_of_tendsto_of_tendsto' e (z.weak_varying p) (fun n =>
      ((z.rep n).aubinMabuchi_bounds w ν (y.rep n)).2)⟩

theorem dist_energy_le : dist z.energy y.energy ≤ dist z.value y.value := by
  rw [Real.dist_eq, dist_eq_norm]
  obtain ⟨lo, hi⟩ := y.bounds w z
  exact abs_le.mpr ⟨(abs_le.mp (integral_le z.μ (z.value - y.value))).1.trans lo,
    hi.trans (abs_le.mp (integral_le y.μ (z.value - y.value))).2⟩

theorem energy_eq (h : z.value = y.value) : z.energy = y.energy := by
  have e := z.dist_energy_le w y
  rw [h, dist_self] at e
  exact dist_eq_zero.mp (le_antisymm e dist_nonneg)

theorem mean_change (q : b.AubinLimit ν) :
    ‖(∫ x, (q.value - z.value) x ∂y.μ) - (∫ x, (q.value - z.value) x ∂z.μ)‖ ≤
      ‖y.value - z.value‖ * (4 * Fintype.card ι) := by
  have p := q.uniform.sub z.uniform
  exact le_of_tendsto_of_tendsto' ((y.weak_varying p).sub (z.weak_varying p)).norm
    ((y.uniform.sub z.uniform).norm.mul_const _) fun n =>
      ((z.rep n).diff (y.rep n)).mean_change w ν ((z.rep n).diff (q.rep n))
        (norm_nonneg _) (y.p n - z.p n).norm_coe_le_norm

theorem derivWithinAt {I : Set ℝ} {t : ℝ} {p : ℝ → b.AubinLimit ν} {f : C(M,ℝ)}
    (d : HasDerivWithinAt (fun r => (p r).value) f I t) :
    HasDerivWithinAt (fun r => (p r).energy) (∫ x, f x ∂(p t).μ) I t :=
  Aubin.first_of_volume (C := 4 * Fintype.card ι) (fun r => (p r).μ) d
    (fun j _ r _ => (p t).mean_change w (p r) (p j)) (fun r _ => (p t).bounds w (p r))

/-- Form of the first variation needed for a lower-norm evolution
operator on a possibly rough open set U. -/
theorem first {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (states : E → b.AubinLimit ν) {ι₀ : E → F} (ev : F →L[ℝ] C(M,ℝ))
    (rep : ∀ e ∈ U, (states e).value = ev (ι₀ e))
    {I : Set ℝ} {t : ℝ} {p : ℝ → E} {f : F} (ht : t ∈ I)
    (adm : MapsTo p I U) (d : HasDerivWithinAt (ι₀ ∘ p) f I t) :
    HasDerivWithinAt (fun r => (states (p r)).energy)
      (∫ x, ev f x ∂(states (p t)).μ) I t := by
  apply derivWithinAt w (p := states ∘ p)
  exact (ev.hasFDerivAt.comp_hasDerivWithinAt t d).congr_of_mem
    (fun _ hr => rep _ (adm hr)) ht

/-- Uniform convergence of the log volume ratios implies both unit
mass and convergence against every continuous test. -/
def ofLog (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {u : ℕ → a.Potential} {p : ℕ → C(M,ℝ)} {f F : C(M,ℝ)}
    (rep : ∀ n, b.Represents (u n) (p n))
    (hp : Tendsto p atTop (𝓝 f))
    (hF : Tendsto (fun n => (⟨b.ratio (u n), b.continuous_ratio _⟩ : C(M,ℝ))) atTop (𝓝 F)) :
    b.AubinLimit ν where
  value := f
  μ := (b.probability ν).withDensity fun x => ENNReal.ofReal (Real.exp (F x))
  probability := by
    have mass : (∫ x, Real.exp (F x) ∂b.probability ν) = 1 := by
      refine tendsto_nhds_unique
        (((WeightedAverage.mass_smooth (b.probability ν)).continuous.tendsto F).comp hF) ?_
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((rep n).normalized w ν).symm)
    refine ⟨?_⟩
    have int := Integrable.of_integral_ne_zero (mass.trans_ne one_ne_zero)
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => (Real.exp_pos _).le),
      mass, ENNReal.ofReal_one]
  u := u
  p := p
  rep := rep
  uniform := hp
  weak g := by
    rw [integral_exp_density F.continuous]
    have a := ((WeightedAverage.moment_smooth (b.probability ν)).continuous.tendsto (F,g)).comp
      (hF.prodMk_nhds (tendsto_const_nhds (x := g)))
    refine a.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [(rep n).probability_ratio w ν, integral_exp_density (b.continuous_ratio _)]
    rfl

end AubinLimit
end Kahler.ComplexCover.Potential
