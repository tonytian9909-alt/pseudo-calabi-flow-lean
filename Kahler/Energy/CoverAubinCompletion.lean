module

public import Kahler.Energy.CoverAubinFirstVariationLimit
public import Kahler.Energy.AubinExtension
public import Kahler.WeightedFunctional

/-! # Aubin–Mabuchi energy beyond the smooth locus

A dense subset has chart metrics. On the whole parameter domain only
the potential and log density are read in the uniform norm. Supporting
inequalities extend to this domain and apply to a derivative in the
uniform norm, including the right derivative at the initial endpoint.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory WeightedAverage

variable {ι κ M E : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : C(M,ℝ)}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

theorem Represents.functional_eq (h : b.Represents u φ) {f : C(M,ℝ)}
    (hf : b.ratio u = f) (g : C(M,ℝ)) :
    functional (b.probability ν) f g = ∫ x, g x ∂u.probability ν := by
  rw [functional_apply, h.probability_ratio w ν, integral_exp_density (b.continuous_ratio u), hf]

variable [TopologicalSpace E] {U D : Set E} {p F : E → C(M,ℝ)}

/-- The completion agrees with all weak volume limits with the same
uniform potential, even at points where no metric is specified. -/
theorem AubinLimit.dist_completion {J : E → ℝ} (sub : D ⊆ U) (dense : U ⊆ closure D)
    (cp : ContinuousOn p U) (cj : ContinuousOn J U)
    (agree : ∀ x ∈ D, ∃ v, b.Represents v (p x) ∧ J x = b.aubinMabuchi ν v (p x))
    (z : b.AubinLimit ν) (x : E) (hx : x ∈ U) : dist (J x) z.energy ≤ dist (p x) z.value := by
  apply ContinuousWithinAt.closure_le (dense hx)
    (((cj x hx).mono sub).dist continuousWithinAt_const)
    (((cp x hx).mono sub).dist continuousWithinAt_const)
  intro y hy
  obtain ⟨v, hv, e⟩ := agree y hy
  have d := (AubinLimit.ofRep ν hv).dist_energy_le w z
  rw [AubinLimit.energy_ofRep, ← e] at d
  exact d

/-- Agreement with chart representatives holds throughout U. The log
density needs to be checked only on D. -/
theorem aubinMabuchi_completion (sub : D ⊆ U) (dense : U ⊆ closure D)
    (cp : ContinuousOn p U) (cf : ContinuousOn F U)
    (rep : ∀ x ∈ D, ∃ u, b.Represents u (p x) ∧ b.ratio u = F x) :
    ∃ J : E → ℝ, ContinuousOn J U ∧
      (∀ x ∈ U, ∀ v, b.Represents v (p x) → J x = b.aubinMabuchi ν v (p x)) ∧
      ∀ {I : Set ℝ} {t : ℝ} {z : ℝ → E} {y : C(M,ℝ)}, t ∈ I → ContinuousOn z I →
        MapsTo z I U → HasDerivWithinAt (p ∘ z) y I t →
        HasDerivWithinAt (J ∘ z) (functional (b.probability ν) (F (z t)) y) I t := by
  classical
  let v (x : E) := if h : x ∈ D then (rep x h).choose else b
  have hv (x : E) (hx : x ∈ D) : b.Represents (v x) (p x) ∧ b.ratio (v x) = F x := by
    rw [show v x = (rep x hx).choose from dite_eq_left hx]
    exact (rep x hx).choose_spec
  let e (x : E) := b.aubinMabuchi ν (v x) (p x)
  let L (x : E) := functional (b.probability ν) (F x)
  have cl : ContinuousOn L U :=
    (functional_smooth (b.probability ν)).continuous.comp_continuousOn cf
  have eq (x) (hx : x ∈ D) (g : C(M,ℝ)) : L x g = ∫ y, g y ∂(v x).probability ν :=
    (hv x hx).1.functional_eq w ν (hv x hx).2 g
  have bound (x) (hx : x ∈ D) (g : C(M,ℝ)) : ‖L x g‖ ≤ ‖g‖ := by
    rw [eq x hx]
    exact (norm_integral_le_of_norm_le_const (μ := (v x).probability ν)
      (ae_of_all _ g.norm_coe_le_norm)).trans (by rw [probReal_univ, mul_one])
  have sandwich (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
      L y (p y - p x) ≤ e y - e x ∧ e y - e x ≤ L x (p y - p x) := by
    rw [eq y hy, eq x hx]
    exact (hv x hx).1.aubinMabuchi_bounds w ν (hv y hy).1
  obtain ⟨J, agree, cont, contract, support⟩ :=
    Aubin.extend sub dense cp (fun _ => cl.clm_apply continuousOn_const) bound sandwich
  refine ⟨J, cont, ?_, ?_⟩
  · intro x hx q hq
    have d := AubinLimit.dist_completion w ν sub dense cp cont
      (fun y hy => ⟨v y, (hv y hy).1, agree hy⟩) (AubinLimit.ofRep ν hq) x hx
    rw [AubinLimit.energy_ofRep] at d
    exact dist_eq_zero.mp (le_antisymm (d.trans (dist_self (p x)).le) dist_nonneg)
  · intro I t z y ht cz az dy
    let B (r : ℝ) := if r ∈ I then L (z r) else 0
    have be (r) (hr : r ∈ I) : B r = L (z r) := ite_eq_left hr
    change HasDerivWithinAt _ (L (z t) y) I t
    rw [← be t ht]
    refine Aubin.first_of_bounds dy ?_ ?_ ?_
    · intro r g
      by_cases hr : r ∈ I
      · rw [be r hr]
        exact contract _ (az hr) g
      simp [B, hr]
    · intro j _
      have c : ContinuousOn (fun r => B r ((p ∘ z) j - (p ∘ z) t)) I := by
        refine ((cl.comp cz az).clm_apply
          (continuousOn_const (c := (p ∘ z) j - (p ∘ z) t))).congr ?_
        intro r hr
        exact congrArg (fun l : C(M,ℝ) →L[ℝ] ℝ => l _) (be r hr)
      exact c t ht
    · intro r hr
      rw [be r hr, be t ht]
      exact support _ (az ht) _ (az hr)

end Kahler.ComplexCover.Potential
