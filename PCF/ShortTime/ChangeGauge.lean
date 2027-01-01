module

public import PCF.Linearization.Estimate
public import PCF.ShortTime.Spatial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel

/-! # Changing the pressure normalization along a solution

The order G, J means source, target. With G the energy gauge and J
the exponential gauge (3.7), the time primitive of P_G − P_J must be
added to the potential. Neither flow is assumed to be solvable.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Set MeasureTheory Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial constants preserve the domain, log density and pressure. -/
structure Translation (G : Operator E F) (e : E) : Prop where
  adm : ∀ a ∈ G.U, ∀ c : ℝ, a + c • e ∈ G.U
  density : ∀ a ∈ G.U, ∀ c : ℝ, G.H (a + c • e) = G.H a
  pressure : ∀ a ∈ G.U, ∀ c : ℝ, G.P (a + c • e) = G.P a
  continuous : ContinuousOn G.P G.U

/-- The scalar readout can be evaluation at any fixed point. The
last field is the constants-only kernel property for two solutions
of the same spatial equation. -/
structure ChangeGauge (G J : Operator E F) where
  one : E
  read : E →L[ℝ] ℝ
  unit : read one = 1
  source : Translation G one
  target : Translation J one
  embedding : J.ι = G.ι
  domain : J.U = G.U
  log : EqOn J.H G.H G.U
  constants : ∀ a ∈ G.U, ∃ c : ℝ, G.P a - J.P a = c • one

namespace ChangeGauge
variable {G J : Operator E F} (d : ChangeGauge G J) {a : E}
  {u : ℝ → E} {T t : ℝ}

def symm : ChangeGauge J G where
  one := d.one
  read := d.read
  unit := d.unit
  source := d.target
  target := d.source
  embedding := d.embedding.symm
  domain := d.domain.symm
  log := d.domain.symm ▸ d.log.symm
  constants x hx := by
    obtain ⟨c,h⟩ := d.constants x (d.domain ▸ hx)
    exact ⟨-c, by rw [neg_smul, ← h, neg_sub]⟩

def correction (a : E) : ℝ := d.read (G.P a - J.P a)

theorem pressure_diff (ha : a ∈ G.U) :
    G.P a - J.P a = d.correction a • d.one := by
  obtain ⟨c,h⟩ := d.constants a ha
  rw [correction, h, map_smul, d.unit, smul_eq_mul, mul_one]

theorem velocity (ha : a ∈ G.U) (c : ℝ) :
    J.velocity (a + c • d.one) = G.velocity a + d.correction a • G.ι d.one := by
  have hj : a ∈ J.U := d.domain.symm ▸ ha
  rw [Operator.velocity, Operator.velocity, d.target.density _ hj, d.target.pressure _ hj,
    d.embedding, d.log ha, ← map_smul, ← d.pressure_diff ha, map_sub]
  abel

def adjust (u : ℝ → E) (t : ℝ) : E :=
  u t + Energy.total (d.correction ∘ u) t • d.one

@[simp] theorem initial (u : ℝ → E) : d.adjust u 0 = u 0 := by simp [adjust]

theorem transfer (s : G.Solution u (Icc 0 T)) : J.Solution (d.adjust u) (Icc 0 T) := by
  have cj : ContinuousOn J.P G.U := d.domain ▸ d.target.continuous
  have cc : ContinuousOn (d.correction ∘ u) (Icc 0 T) :=
    (d.read.continuous.comp_continuousOn (d.source.continuous.sub cj)).comp s.cont s.adm
  refine ⟨s.cont.add ((Energy.total_continuous cc).smul continuousOn_const),
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [d.domain]
    exact d.source.adm _ (s.adm ht) _
  · simp only [adjust, d.embedding, map_add, map_smul, d.velocity (s.adm ht)]
    exact (s.deriv _ ht).add ((Energy.total_deriv cc ht).smul_const _)

/-- Applies to a maximal half-open time window, without a bound at T. -/
theorem transfer_open (s : G.Solution u (Ico 0 T)) : J.Solution (d.adjust u) (Ico 0 T) := by
  have h (t) (ht : t ∈ Ico 0 T) :
      ContinuousWithinAt (d.adjust u) (Ico 0 T) t ∧ d.adjust u t ∈ J.U ∧
      HasDerivWithinAt (fun r => J.ι (d.adjust u r)) (J.velocity (d.adjust u t)) (Ico 0 T) t := by
    obtain ⟨b,lt,hb⟩ := exists_between ht.2
    have k := d.transfer (s.restrict (Icc_subset_Ico_right hb))
    have h' : t ∈ Icc 0 b := ⟨ht.1,lt.le⟩
    have n : Icc 0 b ∈ 𝓝[Ico 0 T] t :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iic b, Iic_mem_nhds lt,fun _ hx => ⟨hx.2.1,hx.1⟩⟩
    exact ⟨(k.cont _ h').mono_of_mem_nhdsWithin n, k.adm h',
      (k.deriv _ h').mono_of_mem_nhdsWithin n⟩
  exact ⟨fun _ ht => (h _ ht).1,fun _ ht => (h _ ht).2.1,fun _ ht => (h _ ht).2.2⟩

include d in
/-- The sets of attainable lifetimes agree for every initial datum. -/
theorem lifetime (a : E) (T : ℝ) :
    (∃ u, u 0 = a ∧ G.Solution u (Ico 0 T)) ↔
      ∃ u, u 0 = a ∧ J.Solution u (Ico 0 T) := by
  constructor
  · rintro ⟨u,h,s⟩
    exact ⟨d.adjust u, (d.initial u).trans h, d.transfer_open s⟩
  · rintro ⟨u,h,s⟩
    exact ⟨d.symm.adjust u, (d.symm.initial u).trans h, d.symm.transfer_open s⟩

/-- The reverse conversion also resets its time primitive at 0. -/
theorem round_trip (s : MapsTo u (Icc 0 t) G.U) (ht : 0 ≤ t) :
    d.symm.adjust (d.adjust u) t = u t := by
  have h : Energy.total (d.symm.correction ∘ d.adjust u) t =
      -Energy.total (d.correction ∘ u) t := by
    rw [Energy.total, Energy.total, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    change d.read (J.P (d.adjust u x) - G.P (d.adjust u x)) = -d.read (G.P (u x) - J.P (u x))
    rw [adjust, d.source.pressure _ (s hx), d.target.pressure _ (d.domain.symm ▸ s hx),
      ← map_neg, neg_sub]
  rw [adjust, h, neg_smul, adjust, show d.symm.one = d.one from rfl, add_neg_cancel_right]

/-- In the energy normalization the correction is also the moving
volume average of the target velocity. No convention on the total
volume is imposed beyond the normalization of this mean. -/
theorem energy (ha : a ∈ G.U) (mean : F →L[ℝ] ℝ) (unit : mean (G.ι d.one) = 1)
    (hg : mean (G.ι (G.P a)) = mean (G.H a)) :
    d.correction a = mean (J.velocity a) := by
  have h := d.velocity ha 0
  rw [zero_smul, add_zero] at h
  rw [h, map_add, Operator.velocity, map_sub, hg, sub_self, zero_add, map_smul, unit,
    smul_eq_mul, mul_one]

/-- For the transferred solution, conservation of the source metric
volume gives exactly (3.8) in the target gauge. -/
theorem volume_normalized {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ev : M → F →L[ℝ] ℝ) {V : ℝ} (s : G.Solution u (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (mass : (∫ x, Real.exp (ev x (G.H (u t))) ∂μ) = V) :
    ∃ w : F, HasDerivWithinAt (fun j => J.ι (d.adjust u j)) w (Icc 0 T) t ∧
      (∫ x, Real.exp (ev x w + ev x (J.ι (J.P (d.adjust u t)))) ∂μ) = V := by
  refine ⟨_, (d.transfer s).deriv t ht, ?_⟩
  have ad := s.adm ht
  have eq : J.H (d.adjust u t) = G.H (u t) :=
    (d.target.density _ (d.domain.symm ▸ ad) _).trans (d.log ad)
  simpa only [Operator.velocity, map_sub, sub_add_cancel, eq] using mass

/-- The pressure part of the linearized equation uses the negative
variation in both gauges. -/
def Q (G : Operator E F) (a v : E) := -(fderiv ℝ G.P a v)

theorem variation (ha : G.U ∈ 𝓝 a)
    (dg : DifferentiableAt ℝ G.P a) (dj : DifferentiableAt ℝ J.P a) (v : E) :
    Q J a v = Q G a v + fderiv ℝ d.correction a v • d.one := by
  have dc : DifferentiableAt ℝ d.correction a :=
    d.read.differentiableAt.comp a (dg.sub dj)
  have e : (G.P - J.P) =ᶠ[𝓝 a] fun x => d.correction x • d.one := by
    filter_upwards [ha] with x hx using d.pressure_diff hx
  have h := (dg.hasFDerivAt.sub dj.hasFDerivAt).unique
    ((dc.hasFDerivAt.smul_const d.one).congr_of_eventuallyEq e)
  have k := DFunLike.congr_fun h v
  change fderiv ℝ G.P a v - fderiv ℝ J.P a v = fderiv ℝ d.correction a v • d.one at k
  rw [Q, Q, ← k]
  abel

section Normalization
variable {M : Type*} [MeasurableSpace M] (μ : Measure M)
  (ev : M → E →L[ℝ] ℝ) (unit : ∀ x, ev x d.one = 1) {V : ℝ}
include unit

/-- With J in (3.7), the correction is determined solely by the
source pressure and the fixed reference measure. -/
theorem exponential (ha : a ∈ G.U) (hv : 0 < V)
    (hn : (∫ x, Real.exp (ev x (J.P a)) ∂μ) = V) :
    d.correction a = Real.log ((∫ x, Real.exp (ev x (G.P a)) ∂μ) / V) := by
  have h (x) : ev x (G.P a) = d.correction a + ev x (J.P a) := by
    rw [sub_eq_iff_eq_add.mp (d.pressure_diff ha), map_add, map_smul, unit, smul_eq_mul, mul_one]
  simp_rw [h, Real.exp_add]
  rw [integral_const_mul, hn, mul_div_cancel_right₀ _ hv.ne', Real.log_exp]

/-- Remove the target weighted mean from the source variation.
For a normalized Poisson solver the zero pairing is supplied by
Poisson.variation_normalized. -/
theorem exponential_variation (ha : G.U ∈ 𝓝 a)
    (dg : DifferentiableAt ℝ G.P a) (dj : DifferentiableAt ℝ J.P a) (v : E)
    (hv : 0 < V) (hn : (∫ x, Real.exp (ev x (J.P a)) ∂μ) = V)
    (hi : Integrable (fun x => ev x (Q G a v) * Real.exp (ev x (J.P a))) μ)
    (hz : (∫ x, ev x (Q J a v) * Real.exp (ev x (J.P a)) ∂μ) = 0) :
    Q J a v = Q G a v -
      ((∫ x, ev x (Q G a v) * Real.exp (ev x (J.P a)) ∂μ) / V) • d.one := by
  have h : Integrable (fun x => Real.exp (ev x (J.P a))) μ := by
    by_contra k
    exact hv.ne' (hn.symm.trans (integral_undef k))
  simp_rw [d.variation ha dg dj v, map_add, map_smul, unit, smul_eq_mul, mul_one, add_mul] at hz
  rw [integral_add hi (h.const_mul _), integral_const_mul, hn] at hz
  have c : fderiv ℝ d.correction a v =
      -((∫ x, ev x (Q G a v) * Real.exp (ev x (J.P a)) ∂μ) / V) := by
    rw [← neg_div, eq_div_iff hv.ne']
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  rw [d.variation ha dg dj v, c, neg_smul, sub_eq_add_neg]

end Normalization

/-- When only the scalar gauge is changed in an elliptic solver,
the spatial constant follows from its Poisson kernel hypothesis. -/
def of_poisson {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P R : Poisson E Y) (ι : E →L[ℝ] F) (H : E → F)
    (read : E →L[ℝ] ℝ) (h : read P.one = 1)
    (hg : Translation (P.evolution ι H) P.one)
    (hj : Translation (R.evolution ι H) P.one)
    (hu : R.U = P.U) (hl : EqOn R.lap P.lap P.U) (hr : EqOn R.rhs P.rhs P.U) :
    ChangeGauge (P.evolution ι H) (R.evolution ι H) where
  one := P.one
  read := read
  unit := h
  source := hg
  target := hj
  embedding := rfl
  domain := hu
  log := fun _ _ => rfl
  constants x hx := by
    have p : P.lap x (P.pressure x) = P.rhs x :=
      sub_eq_zero.mp (congrArg Prod.fst (P.equation hx))
    have r : R.lap x (R.pressure x) = R.rhs x :=
      sub_eq_zero.mp (congrArg Prod.fst (R.equation (show x ∈ R.U by rw [hu]; exact hx)))
    rw [hl hx, hr hx] at r
    apply P.kernel _ hx
    change P.lap x (P.pressure x - R.pressure x) = 0
    rw [map_sub, p, r, sub_self]
end ChangeGauge

/-- Translation invariance of an elliptic solver follows from the
coefficients and the gauge, before constructing any flow. -/
theorem Poisson.translation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace E] [CompleteSpace Y] (P : Poisson E Y) (ι : E →L[ℝ] F) (H : E → F) (e : E)
    (dom : ∀ a ∈ P.U, ∀ c : ℝ, a + c • e ∈ P.U)
    (log : ∀ a ∈ P.U, ∀ c : ℝ, H (a + c • e) = H a)
    (lap : ∀ a ∈ P.U, ∀ c : ℝ, P.lap (a + c • e) = P.lap a)
    (rhs : ∀ a ∈ P.U, ∀ c : ℝ, P.rhs (a + c • e) = P.rhs a)
    (gauge : ∀ a ∈ P.U, ∀ c : ℝ, ∀ p, P.gauge (a + c • e,p) = P.gauge (a,p)) :
    Translation (P.evolution ι H) e := by
  refine ⟨dom,log,?_,fun _ ha => (P.smooth_pressure ha).continuousAt.continuousWithinAt⟩
  intro a ha c
  have h := dom a ha c
  apply (P.solvable h).unique (P.equation h)
  change P.residual (a + c • e,P.pressure a) = 0
  rw [PoissonFamily.residual, lap a ha c, rhs a ha c, gauge a ha c]
  exact P.equation ha

end PCF.ParabolicTheory
