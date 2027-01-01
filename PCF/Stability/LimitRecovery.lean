module

public import PCF.Dissipation.VelocityEnergy
public import PCF.Properness.Change
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # From speed decay to a fixed limit in the original coordinates

Uniform equivalence in moving gauges need not imply uniform equivalence
in fixed coordinates. We first bound the untransformed potential, then
recover a log-density bound by changing representatives and smooth in the
original coordinates. No bounds on the initial high derivatives enter.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {G H X : Type*} [Group G] [MulAction G H] {m : Model H X}
    {q : Observables H X} {err : Errors H} {φ : ℝ → H}
    {K : Set H} {τ c C : ℝ}

theorem regular_tail (ht : 0 < τ) (sol : m.Solution φ (Ici 0)) :
    φ '' Ici (2*τ) ⊆ regular m := by
  rintro _ ⟨t, h, rfl⟩
  refine ⟨φ, _, t, sol, ?_, rfl⟩
  rw [interior_Ici, mem_Ioi]
  exact lt_of_lt_of_le (by positivity) h

/-- A static simultaneous bound for density and C²ᵅ norm, and the
uniform interior estimates used with that exponent. -/
def SecondOrder (m : Model H X) (q : Observables H X) (U : Set H) : Prop :=
  ∃ a : ContinuationEstimates.Norms H m.n, ContinuationEstimates.Higher m.criterionEquation a q.size q.ellipticity ∧
    ∃ B A : ℝ, ∀ h ∈ U, (∀ x, |m.F h x| ≤ B) ∧ a.potential a.α h ≤ A

/-- A union of interior windows of length 2τ in different solutions.
All estimates are uniform in the chosen trajectory and time origin. -/
def interiorStates (m : Model H X) (U : Set H) (τ : ℝ) : Set H :=
  {x | ∃ (φ : ℝ → H) (I : Set ℝ) (s t : ℝ), m.Solution φ I ∧
    t ∈ Ico (s+τ) (s+2*τ) ∧ Ico s (s+2*τ) ⊆ I ∧
    MapsTo φ (Ico s (s+2*τ)) U ∧ φ t = x}

theorem regular_region {U : Set H} (ht : 0 < τ) :
    interiorStates m U τ ⊆ regular m := by
  rintro _ ⟨φ, I, s, t, sol, hw, sub, _, rfl⟩
  refine ⟨φ, I, t, sol, ?_, rfl⟩
  have inside := interior_mono sub
  rw [interior_Ico] at inside
  exact inside ⟨by linarith [hw.1], hw.2⟩

theorem smooth_region {U : Set H} (h : SecondOrder m q U) (ht : 0 < τ) :
    UniformGeometry q (interiorStates m U τ) := by
  obtain ⟨a, high, B, A, bounds⟩ := h
  obtain ⟨D, hD⟩ := high.determinant B A
  constructor
  · intro k
    obtain ⟨M, hM⟩ := high.interiorSmoothing B A (2*τ) τ (by linarith) ht k
    refine ⟨M, ?_⟩
    rintro _ ⟨φ, I, s, t, sol, hw, sub, into, rfl⟩
    exact hM φ I sol s sub (fun j hj => (bounds _ (into hj)).1)
      (fun j hj => (bounds _ (into hj)).2) t hw
  · refine ⟨D, ?_⟩
    rintro _ ⟨φ, _, s, t, _, hw, _, into, rfl⟩
    obtain ⟨hf, ha⟩ := bounds _ (into (show t ∈ Ico s (s+2*τ) from
      ⟨by linarith [hw.1], hw.2⟩))
    exact hD _ hf ha

/-- The compactness input can be applied to the entire family of
regularized local solutions at once. -/
theorem smooth_window [TopologicalSpace H] {size : H → ℝ} {R : ℝ}
    (h : SecondOrder m q {x | size x < R}) (ht : 0 < τ)
    (ascoli : ∀ U, U ⊆ regular m → UniformGeometry q U → ∃ L : Set H, IsCompact L ∧ U ⊆ L) :
    ∃ L : Set H, IsCompact L ∧ ∀ φ, m.Solution φ (Ico 0 (2*τ)) →
      (∀ t ∈ Ico 0 (2*τ), size (φ t) < R) → ∀ t ∈ Ico τ (2*τ), φ t ∈ L := by
  obtain ⟨L, hl, sub⟩ := ascoli _ (regular_region ht) (smooth_region h ht)
  refine ⟨L, hl, fun ψ sol bound t ht' => sub ?_⟩
  exact ⟨ψ, _, 0, t, sol, by simpa only [zero_add] using ht',
    by simp only [zero_add, Subset.rfl], fun _ hj => bound _ (by simpa only [zero_add] using hj),
    rfl⟩

/-- The window estimate needed after (8.13), restricted to the states
that have both a controlled representative and a bounded potential. -/
structure Recovery (G : Type*) [Group G] [MulAction G H] (m : Model H X)
    (q : Observables H X) (K : Set H) : Prop where
  regularize : ∀ B τ : ℝ, 0 < τ → UniformGeometry q
    (interiorStates m (m.orbitSlice G K B) τ)

theorem Recovery.fixed (a : Recovery G m q K) (ht : 0 < τ)
    (sol : m.Solution φ (Ici 0)) (regular : ∀ t, τ ≤ t → ∃ g : G, g • φ t ∈ K)
    (v : Speed (m.potential ∘ φ) (speed m ∘ φ) τ c C)
    {B : ℝ} (init : ∀ x, |m.potential (φ τ) x| ≤ B) :
    UniformGeometry q (φ '' Ici (2*τ)) := by
  have h := a.regularize (C/c + B) τ ht
  suffices sub : φ '' Ici (2*τ) ⊆ interiorStates m (m.orbitSlice G K (C/c + B)) τ by
    constructor
    · intro k
      obtain ⟨M, hM⟩ := h.1 k
      exact ⟨M, fun x hx => hM x (sub hx)⟩
    · obtain ⟨M, hM⟩ := h.2
      exact ⟨M, fun x hx => hM x (sub hx)⟩
  rintro _ ⟨t, ht', rfl⟩
  change 2*τ ≤ t at ht'
  refine ⟨φ, _, t-τ, t, sol, ⟨by linarith, by linarith⟩, fun u hu => ?_, fun u hu => ?_, rfl⟩
  · exact show 0 ≤ u by linarith [hu.1]
  have h : τ ≤ u := by linarith [hu.1]
  exact ⟨regular u h, v.bounded init h⟩

/-- Compactness in the original coordinates with compatibility of the
quantities that will pass to a subsequence. No stationarity of the
subsequence or convergence of the full trajectory is assumed. -/
structure Limits [TopologicalSpace H] (m : Model H X) (q : Observables H X)
    (err : Errors H) : Prop where
  extract : ∀ U, U ⊆ regular m → UniformGeometry q U → ∃ L : Set H, IsCompact L ∧ U ⊆ L ∧
    ContinuousOn q.diss L ∧ (∀ x, ContinuousOn (fun h => m.potential h x) L) ∧
    (∀ h ∈ L, q.diss h = 0 → IsCscK m q h)
  high : ∀ U, U ⊆ regular m → UniformGeometry q U → ∀ l, IsCscK m q l → ∀ k, ∃ B : ℝ, 0 ≤ B ∧
    ∀ h ∈ U, err.potential k h l ≤ B
  zeroth : ∀ h l B, (∀ x, |m.potential h x - m.potential l x| ≤ B) → err.potential 0 h l ≤ B

/-- Combining (8.11) and (8.13) identifies one stationary limit and
controls the error to that same limit for every later time. -/
theorem Limits.tail [TopologicalSpace H] [FirstCountableTopology H]
    (compact : Limits m q err) (ht : 0 < τ)
    (sol : m.Solution φ (Ici 0)) (geometry : UniformGeometry q (φ '' Ici (2*τ)))
    (v : Speed (m.potential ∘ φ) (speed m ∘ φ) τ c C)
    (diss : Tendsto (q.diss ∘ φ) atTop (𝓝 0)) :
    ∃ l, IsCscK m q l ∧ StableTail err φ l (2*τ) ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (φ ∘ u) atTop (𝓝 l) := by
  obtain ⟨L, hc, sub, hd, hp, zero⟩ := compact.extract _ (regular_tail ht sol) geometry
  let σ := fun j : ℕ => (j:ℝ) + 2*τ
  have mem (j : ℕ) : φ (σ j) ∈ L :=
    sub ⟨_, le_add_of_nonneg_left (Nat.cast_nonneg j), rfl⟩
  obtain ⟨l, hl, κ, hκ, lim⟩ := hc.tendsto_subseq (x := φ ∘ σ) mem
  have late : Tendsto (σ ∘ κ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (2*τ) tendsto_natCast_atTop_atTop).comp
      hκ.tendsto_atTop
  have within : Tendsto ((φ ∘ σ) ∘ κ) atTop (𝓝[L] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall (fun j => mem (κ j))⟩
  have stationary : q.diss l = 0 := tendsto_nhds_unique
    ((hd l hl).tendsto.comp within) (diss.comp late)
  refine ⟨l, zero l hl stationary, ⟨⟨c, v.positive, C/c,
    div_nonneg v.nonneg v.positive.le, ?_⟩, ?_⟩, σ ∘ κ, late, lim⟩
  · intro t ht'
    apply compact.zeroth
    intro x
    have point (y : X) : Tendsto (fun j => m.potential (φ ((σ ∘ κ) j)) y) atTop
        (𝓝 (m.potential l y)) := ((hp y l hl).tendsto.comp within)
    apply (v.tail late point (show τ ≤ t by linarith) x).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr v.positive.le)))
      (div_nonneg v.nonneg v.positive.le)
  · intro k
    obtain ⟨B, hB, high⟩ := compact.high _ (regular_tail ht sol) geometry l (zero l hl stationary) k
    exact ⟨B, hB, fun t h => high _ ⟨t, h, rfl⟩⟩

end PCF.Flow.ParabolicTheory
