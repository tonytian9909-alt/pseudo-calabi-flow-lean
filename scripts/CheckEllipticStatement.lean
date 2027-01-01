import LCMA
import PCF.StaticEstimates

/- Independent checks of the density range, both volume conventions,
the trace coefficient and the endpoint K = 0 in the survey. -/
set_option autoImplicit false
set_option warningAsError true
namespace Survey.Elliptic
open Kahler Kahler.ComplexCover LCMA MeasureTheory
open scoped ENNReal

variable {κ X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
    {b : a.Potential} {g : b.SameClass} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- Equation (4.1). Start with static references, not a resolvent bound.
Both exponents and the coefficient precede the metric and the data. -/
example (ref : PCF.Flow.LCMAReferences b) (hd : b.BackgroundDistance)
    (hb : b.Smooth) (hn : 0 < n) {l Λ : ℝ} (hl : 0 < l) (hle : l ≤ Λ) :
    ∃ α η C : ℝ, 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
      ∀ k : b.SameClass, k.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio k.val x) ∧ Real.exp (b.ratio k.val x) ≤ Λ) →
      ∀ (v : C(X,ℝ)) (f : X → ℝ), a.SmoothScalar v →
      (∫ x, v x ∂b.probability ν) = 0 → (∀ x, k.val.laplacian v x = f x) →
      ∀ K : ℝ, 0 ≤ K → (∀ x, |f x| ≤ K * Wedge.trace (b.frame k.val x).w) →
      max (ENNReal.ofReal ‖v‖) (holderSeminorm (α*η) v) ≤ ENNReal.ofReal (C*K) := by
  obtain ⟨s, q⟩ := ref.regularity ν hd hb hn l Λ hl hle
  exact ⟨s.α, s.η, 2*(1+s.D)*s.T, s.pos, s.lt, s.eta_pos, s.eta_lt, s.traceConstant_nonneg,
    fun k hk rho v _ hv mean eq _ hk' bound =>
      (q k hk rho).trace_norm (fun i => (hv i).of_le (by simp)) mean eq hk' bound⟩

variable {s : ModulusConstants} {Λ : ℝ} {w : a.Partition}

/-- A zero forcing bound gives the zero solution with no division by K. -/
example (e : SourceEstimates w ν g s Λ) :
    ChartSolution ν g (fun _ => 0) (fun _ => 0) := by
  have sz : ∀ᵐ x ∂g.val.probability ν, |(0:ℝ)| ≤ 0 * Wedge.trace (b.frame g.val x).w := by simp
  obtain ⟨v,hv,_,_,bd,_⟩ := e.solve_trace (f := fun _ => 0)
    aemeasurable_const (by simp) le_rfl sz
  have eq : v = 0 := norm_le_zero_iff.mp (by simpa using bd)
  rw [eq] at hv
  exact hv

/-- A nonzero constant source fails the moving-mean test. -/
example : ¬ ∃ u : X → ℝ, ChartSolution ν g u (fun _ => 1) := by
  rintro ⟨u,h⟩
  have eq := (h.tested a.cutoffs ν).source_mean
  simp at eq

/-- For a continuous representative the real error in (4.2) may be used
only after proving that the extended norm is finite. -/
example {v : C(X,ℝ)} {f : X → ℝ} (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g v f) {t : ℝ} (ht : 0 < t) (le : t ≤ 1) :
    let E := sourceError w ν g f t
    E < ∞ ∧ continuousModulus v (t ^ s.α⁻¹) ≤ (2+s.D)*E.toReal ∧
      (2+s.D)*E.toReal ≤ (2+s.D)*s.C*continuousModulus v (t ^ (s.η/2)) := by
  obtain ⟨lo,hi⟩ := (e.solution sol).modulus v Filter.EventuallyEq.rfl t ht le
  have fin := hi.trans_lt ENNReal.ofReal_lt_top
  have nn := add_nonneg zero_le_two s.smoothing_nn
  refine ⟨fin, ?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin.ne) lo
    rwa [ENNReal.toReal_ofReal (continuousModulus_nonneg v _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal nn] at h
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nn
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    rwa [ENNReal.toReal_ofReal (mul_nonneg s.approximation_pos.le (continuousModulus_nonneg v _))] at h

end Survey.Elliptic
