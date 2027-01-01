module

public import Kahler.CoverMass
public import PCF.W1pEstimate.Evolution.CoverPath
public import PCF.W1pEstimate.Static.CoverTransfer

/-! # Small log-density estimate on an open complex cover

All estimates use the same background potential and Haar normalization.
The volume budget comes from the Kähler class. Only the zero-order
bounds need to be supplied at the coarse threshold |F| ≤ 1.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Set SmallF
open scoped Topology

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} {c : CoverPath b} {p t T ε q : ℝ} {g : Geometry n p}

/-- Spatial bounds for the normalized representatives. The signs of
the two curvature estimates refer to the same background metric. -/
structure BoundsAt (c : CoverPath b) (g : Geometry n p) (t : ℝ) : Prop where
  potential : ∀ x, |c.φ t x| ≤ g.phi
  pressure : ∀ x, |c.P t x| ≤ g.pressure
  lower : ∀ x i j, -g.B ≤ (b.frame (c.u t) x).R i j
  ricci : c.Ricci t g.C

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def At.smallChart (d : c.Joint (Ioo 0 T)) (ht : t ∈ Ioo 0 T)
    (v : c.At t g.m) (r : c.BoundsAt g t)
    (vol : (c.slice ν t).μ.real univ ≤ g.V) :
    ChartData κ κ (Fin n → ℂ) g (c.slice ν) (v.chart isOpen_Ioo d ht) ν where
  moving := v.onSlice ν isOpen_Ioo d ht w g.data.constants.K g.ricci r.ricci
  reference := Static.Pressure.Atlas.of_cover_background (c.represents t) w ν
  bounded x := by
    change |((c.u t).pull b (c.P t) x 0).re| ≤ _
    rw [(c.u t).pull_center, Complex.ofReal_re]
    exact r.pressure x
  pressure := Static.Pressure.Atlas.Tests.of_cover_self (c.represents t) w ν v.pressure _
  background := b.frame (c.u t)
  trace := TraceSlice.of_cover ν (c.pressure t) (c.represents t) r.potential r.lower
  atlas := (c.represents t).atlas w ν
  sections := ((c.represents t).cutoffs w ν).sections
  chartTests := Static.Trace.ChartTests.of_cover (c.represents t) w ν p g.lam
  volume := vol

include w in
theorem mass (c : CoverPath b) (t : ℝ) :
    (c.slice ν t).μ.real univ = (b.volume ν).real univ :=
  ((c.represents t).mass_real w ν).symm

/-- Conditions before imposing the small threshold. The mass budget
is independent of the trajectory. All assumptions on the solution
are restricted to the open interval. -/
structure Estimates (c : CoverPath b) (g : Geometry n p) (T : ℝ) : Prop where
  joint : c.Joint (Ioo 0 T)
  equation : ∀ r ∈ Ioo 0 T, Nonempty (c.At r g.m)
  bounds : ∀ r ∈ Ioo 0 T, c.BoundsAt g r
  volume : (b.volume ν).real univ ≤ g.V

variable {ν} (e : Estimates ν c g T)
  (hf : ∀ r ∈ Ioo 0 T, ∀ x, |c.F r x| ≤ g.data.constants.δ)

include w e

theorem Estimates.volume_le (t : ℝ) : (c.slice ν t).μ.real univ ≤ g.V :=
  (mass w ν c t).le.trans e.volume

include hf

/-- The chart data are conclusions, including the identifications for
nearby times. No differentiation at t = 0 or norm of the initial
gradient occurs. -/
theorem small_weighted (ht : t ∈ Ioo 0 T) :
    t^p * (c.slice ν t).raw (2*p) ≤ g.data.constants.bound T := by
  let := b.volume_finite ν
  have mv := c.moving ν isOpen_Ioo e.joint g.data.constants.K
  refine weighted_of_charts (σ := c.slice ν) (b := g) (κ := κ) (κ' := κ)
    (E := Fin n → ℂ) (ω := ν) mv.toFamily ?_ ?_ ?_ hf ht
  · simpa only [isOpen_Ioo.interior_eq] using mv.velocity
  · simpa only [isOpen_Ioo.interior_eq] using! mv.variation
  · intro r hr
    obtain ⟨v⟩ := e.equation r hr
    exact ⟨_, ⟨v.smallChart w ν e.joint hr (e.bounds r hr) (e.volume_le w r)⟩⟩

theorem small_moment (he : 0 < ε) (ht : t ∈ Ico ε T) :
    (c.slice ν t).raw (2*p) ≤ g.data.constants.bound T / ε ^ p := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos he p), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he.le ht.1 g.data.constants.pos.le)
    ((c.slice ν t).raw_nonneg _)).trans (small_weighted w e hf ⟨he.trans_le ht.1, ht.2⟩)

theorem small_sobolev (hq : 0 < q) (hqp : q ≤ 2*p) (he : 0 < ε) (ht : t ∈ Ico ε T) :
    sobolev ((c.u t).volume ν) q (c.F t) (fun x => Static.Trace.gradientAt (b.frame (c.u t) x)) ≤
      g.data.constants.sobolevBound T ε q := by
  let s := c.slice ν t
  let := s.finite
  have vol := e.volume_le w t
  refine sobolev_le (μ := s.μ) (g := s.gradF) hq g.data.constants.δ_pos.le
    s.contF (hf t ⟨he.trans_le ht.1, ht.2⟩) vol ?_
  exact Real.rpow_le_rpow (s.raw_nonneg q)
    ((s.lower_moment hq hqp).trans (add_le_add vol (small_moment w e hf he ht)))
    (inv_nonneg.mpr hq.le)

open Static

/-- The moving test at p controls exactly the moment used in the
metric comparison at p − 1. No further loss of exponent is needed.
Taking p = traceOrder n q + 1 is sufficient for every finite q > 0. -/
theorem small_background (hq : 0 < q) (order : traceOrder n q + 1 ≤ p)
    (he : 0 < ε) (ht : t ∈ Ico ε T) :
    let hp := lt_of_lt_of_le (traceOrder_bounds n q).1 (le_sub_iff_add_le.mpr order)
    let k := Trace.parameters hp g.bisectional g.dimension g.volume g.phi 1
    sobolev (b.volume ν) q (c.F t) (fun x => fixedGradientAt (b.frame (c.u t) x)) ≤
      k.sobolevCost ((b.volume ν).real univ) 1 q (g.data.constants.bound T / ε^p) := by
  have ht' : t ∈ Ioo 0 T := ⟨he.trans_le ht.1, ht.2⟩
  have r := e.bounds t ht'
  exact MetricSlice.compare_cover (c.represents t) w ν hq order g.bisectional g.dimension
    g.volume zero_le_one r.potential r.lower (fun x => (hf t ht' x).trans g.data.constants.δ_le_one)
    (e.volume_le w t) (small_moment w e hf he ht)

omit e hf in
/-- Uniform form for both metrics. The same threshold is fixed before
the time interval, the waiting time and the solution. The spatial
bounds are requested only at the coarse density threshold one. -/
theorem uniform_small (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hn : 0 < n) (hq : 0 < q) {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (A m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T ε : ℝ, 0 < ε → ∃ L : ℝ,
      ∀ f : CoverPath b, f.Joint (Ioo 0 T) →
      (∀ r ∈ Ioo 0 T, Nonempty (f.At r m)) →
      (∀ r ∈ Ioo 0 T, (∀ x, |f.F r x| ≤ 1) →
        (∀ x, |f.φ r x| ≤ A) ∧ (∀ x, |f.P r x| ≤ D) ∧
        (∀ x i j, -B ≤ (b.frame (f.u r) x).R i j) ∧ f.Ricci r C) →
      (∀ r ∈ Ioo 0 T, ∀ x, |f.F r x| ≤ δ) → ∀ t ∈ Ico ε T,
        sobolev ((f.u t).volume ν) q (f.F t)
          (fun x => Trace.gradientAt (b.frame (f.u t) x)) ≤ L ∧
        sobolev (b.volume ν) q (f.F t) (fun x => fixedGradientAt (b.frame (f.u t) x)) ≤ L := by
  let p := traceOrder n q + 1
  let V₀ := (b.volume ν).real univ
  let V := max 1 V₀
  have hp : 2 < p := by unfold p; linarith only [(traceOrder_bounds n q).1]
  have hv : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  let g : Geometry n p := ⟨V, B, C, m, A, D, hn, hp.le, hv, hB, hC, hD⟩
  let c := g.data.constants
  let k := Trace.parameters (show 1 < p - 1 by linarith only [hp]) hB hn hv A 1
  refine ⟨c.δ, c.δ_pos, c.δ_le_one, ?_⟩
  intro T ε he
  refine ⟨max (c.sobolevBound T ε q)
    (k.sobolevCost V₀ 1 q (c.bound T / ε^p)), ?_⟩
  intro f d flow coarse small t ht
  have bounds (r : ℝ) (hr : r ∈ Ioo 0 T) : f.BoundsAt g r := by
    obtain ⟨ha, hd, hl, hc⟩ := coarse r hr
      (fun x => (small r hr x).trans c.δ_le_one)
    exact ⟨ha, hd, hl, hc⟩
  have est : Estimates ν f g T := ⟨d, flow, bounds, le_max_right _ _⟩
  have hqp : q ≤ 2*p := traceOrder_moment (n := n) le_rfl
  exact ⟨(small_sobolev w est small hq hqp he ht).trans (le_max_left _ _),
    (small_background w est small hq le_rfl he ht).trans (le_max_right _ _)⟩

end PCF.ContinuationEstimates.CoverPath
