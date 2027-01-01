module

public import PCF.W1pEstimate.Static.CoverWeights
public import PCF.W1pEstimate.Evolution.CoverForward

/-! # The background atlas for the pressure criterion

The potential and density ratio determine both weighted tests in the
same normal coordinates. Their scalar representatives only require
spatial derivatives. The velocity offset is added to the pressure in
the background chart, so the shift used for smoothing has opposite sign.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Filter Set Potential Static.Potential
open Pressure.Geometry.Order
open scoped Topology ComplexConjugate

variable {n : ℕ} {κ M T : Type*}

namespace CoverPath
variable [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} {c : CoverPath b} {t : ℝ} {I : Set ℝ}

namespace At
variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {g : Pressure.Geometry n} {ω : ℝ → ℝ}
  (v : c.At t g.R₀) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)
  (w : a.Partition) (o : g.Order) (σ : SmoothingScale ω o.parameters.allowance)

/-- One C² probe supplies the scalar changes used by both Green tests. -/
theorem referenceScalars {f : M → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) :
    Scalars o σ (v.forwardChart op d ht) ((c.represents t).atlas w ν)
      (c.forward (o.lam σ) t) (c.gradient g.b t) (b.pull (c.u t) f) := by
  let q := v.forwardChart op d ht
  let s := b.frame (c.u t)
  have tr := (c.represents t).transitions w ν
  have df := b.smooth_pull (c.u t) (by norm_num) hf
  have hp (x : M) : (q x).P =ᶠ[𝓝 0] b.pull (c.u t) (fun y => c.P t y + v.offset) x :=
    Eventually.of_forall fun _ => (Complex.ofReal_add _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ChartGreen.scalar_of_cover (c.represents t) w ν
      (fun x => (s x).smooth_phi.of_le (by norm_num)) (c.represents t).phi
  · exact ChartGreen.scalar_of_cover (c.represents t) w ν (fun x => (s x).smooth_F)
      (b.frame_F (c.u t))
  · exact ChartGreen.scalar_of_cover (c.represents t) w ν (fun x => (q x).pressure) hp
  · exact ChartGreen.scalar_of_cover (c.represents t) w ν df (fun _ => EventuallyEq.rfl)
  · exact tr.scalar (fun x => (Forward.smooth_exponent (s x) (o.lam σ)).cexp.mul
      (s x).smooth_S) (forward_germ (c.represents t) (o.lam σ))
  · exact tr.scalar (fun x => g.b.smooth_test (s x) 2) (gradient_germ (c.represents t) g.b 2)
  · intro x
    filter_upwards [hp x] with z hz
    rw [hz]
    exact Complex.conj_ofReal _
  · exact fun _ => Eventually.of_forall fun _ => Complex.conj_ofReal _
  · exact fun x => (df x).differentiableAt (by norm_num)

variable (val : T → M → ℝ)
  (hv : ∀ z i, ContDiffOn ℝ 2 (val z ∘ a.e i) (a.e i).source)
  (hφ : ∀ x, |c.φ t x| ≤ g.b.A) (hP : ∀ x, |c.P t x + v.offset| ≤ g.P₀)
  (hcurv : ∀ x, (b.frame (c.u t) x).curvatureLower g.b.R)
  (hr : c.Ricci t g.b.ric) (hvol : ((c.u t).volume ν).real univ ≤ g.V)

/-- All spatial scalar laws and time identifications, before applying
any derivative estimates on the smoothing operator. -/
def referenceData :
    ReferenceData o σ (c.pressureSlice ν) c.P (c.forward (o.lam σ)) (c.gradient g.b)
      val κ (Fin n → ℂ) ν t where
  q := v.forwardChart op d ht
  atlas := (c.represents t).atlas w ν
  localMap := b.param (c.u t)
  cut := (c.represents t).cutoffs w ν
  volume := hvol
  trace x := by
    change 1 + ((b.frame (c.u t) x).T 0).re = 1 + Wedge.trace (b.frame (c.u t) x).w
    rw [b.frame_T_swap, b.frame_trace_swap]
  offset := -v.offset
  agrees := v.forward_agrees op d ht
  potential x := by
    change |((b.frame (c.u t) x).phi 0).re| ≤ _
    rw [(c.represents t).phi_eq, Complex.ofReal_re]
    exact hφ x
  pressure x := by
    rw [v.forward_agrees op d ht, sub_neg_eq_add]
    exact hP x
  ricci := hr.diagonal
  curvature := hcurv
  log := v.forward_log op d ht
  grad := v.forward_grad op d ht g.b
  lap := v.forward_lap op d ht (o.lam σ)
  lift z := b.pull (c.u t) (val z)
  value z x := by
    change (b.pull (c.u t) (val z) x 0).re = _
    rw [b.pull_center, Complex.ofReal_re]
  scalars z := v.referenceScalars ν op d ht w o σ (hv z)

def reference {seminorm : T → ℝ}
    (cmp : ∀ z, seminorm z < 1/σ.r → seminorm z < 1/σ.r^2 → ∀ x,
      ((b.frame (c.u t) x).normSq (b.pull (c.u t) (val z) x) 0).re ≤ (g.C₁/σ.r)^2) :
    ReferenceSlice o σ (c.pressureSlice ν) c.P (c.forward (o.lam σ)) (c.gradient g.b)
      val seminorm κ (Fin n → ℂ) ν t where
  toReferenceData := v.referenceData ν op d ht w o σ val hv hφ hP hcurv hr hvol
  compare := cmp

end At
end CoverPath
end PCF.ContinuationEstimates
