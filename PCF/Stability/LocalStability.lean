module

public import PCF.Stability.LimitProximity
import Mathlib.Tactic.Linarith

/-! # Stability and exponential decay near a cscK limit

Chen–Zheng, Theorem 8.4 and Corollary 8.5.

The radius is measured in C²ᵅ. This theorem is independent of the later
volume-ratio stability criterion. High derivatives may be unbounded near
the initial time, so the common rate is stated only on a positive tail.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {G H X V Z : Type*} [Group G] [MulAction G H] {m : Model H X}
    {q : Observables H X} {err : Errors H} {φ : ℝ → H}
    {K : Set H} {τ r R : ℝ} {size defect : H → ℝ} {a : Rayleigh V Z}

/-- The constants in this estimate are allowed to depend on the order.
The exponent and the limiting state are common to every order. -/
def TailRate (err : Errors H) (φ : ℝ → H) (l : H) (s : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, s ≤ t →
    err.total k (φ t) l ≤ C * Real.exp (-δ * (t-s))

/-- Corollary 8.5 at the level of potentials. Injectivity is needed only
to identify normalized representatives, not to identify pointwise limits. -/
theorem unique_cluster {l y : H} (h : StableTail err φ l τ)
    (point : ∀ x u w, |m.potential u x - m.potential w x| ≤ err.potential 0 u w)
    (inj : Function.Injective m.potential) {ι : Type*} {F : Filter ι} [F.NeBot]
    {σ : ι → ℝ} (ht : Tendsto σ F atTop)
    (hy : ∀ x, Tendsto (fun i => m.potential (φ (σ i)) x) F (𝓝 (m.potential y x))) :
    y = l := by
  obtain ⟨d, hd, C, _, bound⟩ := h.1
  apply inj
  funext x
  have limit := (decay_limit hd τ).const_mul C
  rw [mul_zero] at limit
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto
    ((hy x).sub_const (m.potential l x)).abs (limit.comp ht) ?_) (abs_nonneg _)
  exact (ht.eventually (eventually_ge_atTop τ)).mono
    (fun i hi => (point x _ _).trans (bound (σ i) hi))

/-- In the absence of holomorphic vector fields one can additionally
identify the limit with the original reference by cscK uniqueness. -/
theorem original_reference {l base : H} (hl : IsCscK m q l)
    (rigid : ∀ y, IsCscK m q y → y = base)
    (rate : TailRate err φ l τ) : TailRate err φ base τ :=
  rigid l hl ▸ rate

/-- Spatial interpolation and metric comparison can be supplied without
estimates on the initial high derivatives. -/
structure Comparison (m : Model H X) (q : Observables H X) (err : Errors H) : Prop where
  interpolate : ∀ k : ℕ, ∃ I : ℝ, 0 ≤ I ∧ ∀ x ∈ regular m, ∀ y, IsCscK m q y →
    err.potential (k + 2) x y ^ 2 ≤ I * (err.potential 0 x y * err.potential (2*k + 4) x y)
  metric : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ regular m, ∀ y, IsCscK m q y →
    err.metric k x y ≤ K * err.potential (k + 2) x y

variable [TopologicalSpace H] [FirstCountableTopology H]

/-- Once the entire tail has uniform geometry, the interpolation argument
does not require a group, a gauge choice, or a recovery map. -/
theorem Limits.convergence_of_geometry (limits : Limits m q err)
    (cmp : Comparison m q err) (ht : 0 < τ) (sol : m.Solution φ (Ici 0))
    (geometry : UniformGeometry q (φ '' Ici (2*τ)))
    {δ C : ℝ} (v : Speed (m.potential ∘ φ) (speed m ∘ φ) τ δ C)
    (diss : Tendsto (q.diss ∘ φ) atTop (𝓝 0)) :
    ∃ l, IsCscK m q l ∧ StableTail err φ l (2*τ) ∧ TailRate err φ l (2*τ) ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (φ ∘ u) atTop (𝓝 l) := by
  obtain ⟨l, hl, tail, sub⟩ := limits.tail ht sol geometry v diss
  refine ⟨l, hl, tail, tail_rate_of_interpolation ?_ ?_ tail, sub⟩
  · intro k
    obtain ⟨I, hi, comp⟩ := cmp.interpolate k
    exact ⟨I, hi, fun t h => comp _ (regular_tail ht sol ⟨t, h, rfl⟩) l hl⟩
  · intro k
    obtain ⟨M, hm, comp⟩ := cmp.metric k
    exact ⟨M, hm, fun t h => comp _ (regular_tail ht sol ⟨t, h, rfl⟩) l hl⟩

/-- Conclude convergence once decay of the energy and velocity
are available. The velocity bound is integrated before applying the fixed
coordinate elliptic estimate. -/
theorem convergence_of_speed (recovery : Recovery G m q K) (limits : Limits m q err)
    (cmp : Comparison m q err) (ht : 0 < τ) (sol : m.Solution φ (Ici 0))
    (regular : ∀ t, τ ≤ t → ∃ g : G, g • φ t ∈ K)
    (init : ∃ B, ∀ x, |m.potential (φ τ) x| ≤ B)
    {δ C : ℝ} (v : Speed (m.potential ∘ φ) (speed m ∘ φ) τ δ C)
    (diss : Tendsto (q.diss ∘ φ) atTop (𝓝 0)) :
    ∃ l, IsCscK m q l ∧ StableTail err φ l (2*τ) ∧ TailRate err φ l (2*τ) ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (φ ∘ u) atTop (𝓝 l) := by
  obtain ⟨_, start⟩ := init
  have geometry := recovery.fixed ht sol regular v start
  exact limits.convergence_of_geometry cmp ht sol geometry v diss

/-- Conclude convergence once the signed energy terms and moment estimates
are available. The velocity bound is integrated before applying the fixed
coordinate elliptic estimate. -/
theorem convergence (recovery : Recovery G m q K) (limits : Limits m q err)
    (cmp : Comparison m q err) (ht : 0 < τ) (sol : m.Solution φ (Ici 0))
    (regular : ∀ t, τ ≤ t → ∃ g : G, g • φ t ∈ K)
    (init : ∃ B, ∀ x, |m.potential (φ τ) x| ≤ B)
    {c : ℝ} (hc : 0 < c) (gap : ∀ v, a.admissible v → c * a.grad v ≤ a.pure v)
    {b : ℝ → ℝ} (small : ∀ t, τ ≤ t → b t ≤ c)
    (data : KineticData a m q φ τ b) :
    ∃ l, IsCscK m q l ∧ StableTail err φ l (2*τ) ∧ TailRate err φ l (2*τ) ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (φ ∘ u) atTop (𝓝 l) := by
  obtain ⟨diss, C, v⟩ := data.decay ht sol hc gap small
  exact convergence_of_speed recovery limits cmp ht sol regular init v diss

variable [TopologicalSpace V]

omit [FirstCountableTopology H] in
/-- Select the gap before choosing the radius or the solution. -/
theorem global_gauges (w : Windows G m size K r R τ)
    (basin : Basin G m.mabuchi size defect K) (loc : LocalTheory m)
    (spec : Spectrum a)
    : ∃ c : ℝ, 0 < c ∧ (∀ v, a.admissible v → c * a.grad v ≤ a.pure v) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0) ∧
        (∀ ψ, ψ 0 = h → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
        (∀ t, 0 ≤ t → ∃ g : G, size (g • φ t) < R ∧ (τ ≤ t → g • φ t ∈ K)) ∧
        ∃ σ : ℝ → G, ∀ t, τ ≤ t → σ t • φ t ∈ K ∧ defect (σ t • φ t) ≤ c := by
  obtain ⟨c, hc, gap⟩ := a.gap spec.compact spec.lsc spec.nonneg spec.normalize spec.kernel
  obtain ⟨ε, he, start⟩ := w.global basin loc hc
  refine ⟨c, hc, gap, ε, he, fun h hh => ?_⟩
  obtain ⟨ψ, init, sol, uniq, reg⟩ := start h hh
  have gauges (t : ℝ) : ∃ g : G, τ ≤ t → g • ψ t ∈ K ∧ defect (g • ψ t) ≤ c := by
    by_cases h : τ ≤ t
    · obtain ⟨g, _, hg⟩ := reg t (w.time.le.trans h)
      exact ⟨g, hg⟩
    · exact ⟨1, fun ht => (h ht).elim⟩
  choose σ hσ using gauges
  refine ⟨ψ, init, sol, uniq, ?_, σ, hσ⟩
  intro t ht
  obtain ⟨g, hg, hk⟩ := reg t ht
  exact ⟨g, hg, fun h => (hk h).1⟩

/-- Small-data stability. Choose a positive spectral gap on the compact
set, and only then the initial radius. The gauges supplied by §7 need not
converge and are not part of the final rate estimate. -/
theorem stability (w : Windows G m size K r R τ)
    (basin : Basin G m.mabuchi size defect K) (loc : LocalTheory m)
    (spec : Spectrum a)
    (tests : ∀ ψ, m.Solution ψ (Ici 0) → ∀ σ : ℝ → G,
      (∀ t, τ ≤ t → σ t • ψ t ∈ K) →
      Nonempty (KineticData a m q ψ τ (fun t => defect (σ t • ψ t))))
    (bounded : ∀ h, ∃ B, ∀ x, |m.potential h x| ≤ B)
    (recovery : Recovery G m q K) (limits : Limits m q err)
    (cmp : Comparison m q err) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0) ∧
        (∀ ψ, ψ 0 = h → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
        (∀ t, 0 ≤ t → ∃ g : G, size (g • φ t) < R ∧ (τ ≤ t → g • φ t ∈ K)) ∧
        Damped (q.diss ∘ φ) τ c ∧
        ∃ l, IsCscK m q l ∧ StableTail err φ l (2*τ) ∧ TailRate err φ l (2*τ) ∧
          ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (φ ∘ u) atTop (𝓝 l) := by
  obtain ⟨c, hc, gap, ε, he, start⟩ := global_gauges w basin loc spec
  refine ⟨c, hc, ε, he, fun h hh => ?_⟩
  obtain ⟨ψ, init, sol, uniq, reg, σ, hσ⟩ := start h hh
  obtain ⟨data⟩ := tests ψ sol σ (fun t ht => (hσ t ht).1)
  refine ⟨ψ, init, sol, uniq, reg, data.first ▸ data.damped gap (fun t ht => (hσ t ht).2),
    convergence recovery limits cmp w.time sol
    (fun t ht => ⟨σ t, (hσ t ht).1⟩) (bounded _) hc gap (fun t ht => (hσ t ht).2) data⟩

/-- Given any prescribed C²ᵅ neighborhood, shrink the initial ball
again to control both the entire trajectory and its limiting cscK state
in the original coordinates. The extra input is compact-family velocity
interpolation, not stability for data with small volume ratio. -/
theorem nearby (w : Windows G m size K r R τ)
    (basin : Basin G m.mabuchi size defect K) (loc : LocalTheory m)
    (spec : Spectrum a)
    (tests : ∀ ψ, m.Solution ψ (Ici 0) → ∀ σ : ℝ → G,
      (∀ t, τ ≤ t → σ t • ψ t ∈ K) →
      Nonempty (DirichletData a (q.diss ∘ ψ) τ (fun t => defect (σ t • ψ t))))
    (recovery : Recovery G m q K) (limits : Limits m q err)
    (cmp : Comparison m q err) (n : NearReference G m q size K τ)
    {η : ℝ} (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ φ, φ 0 = h ∧ m.Solution φ (Ici 0) ∧
        (∀ ψ, ψ 0 = h → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
        (∀ t, 0 ≤ t → size (φ t) < η) ∧
        ∃ l, IsCscK m q l ∧ size l < η ∧ StableTail err φ l (2*τ) ∧ TailRate err φ l (2*τ) := by
  obtain ⟨c, hc, gap, ε, hε, start⟩ := global_gauges w basin loc spec
  obtain ⟨δ, hδ, stay⟩ := n.stays w basin recovery limits hc (half_pos he)
  refine ⟨_, lt_min hε hδ, ?_⟩
  intro h hh
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hh
  obtain ⟨ψ, init, sol, uniq, _, σ, hσ⟩ := start h h₁
  obtain ⟨data⟩ := tests ψ sol σ (fun t ht => (hσ t ht).1)
  have nn (t) (ht : τ ≤ t) : 0 ≤ (q.diss ∘ ψ) t :=
    (data.energy t ht) ▸ (spec.nonneg _).1
  have kin := data.damped nn gap (fun t ht => (hσ t ht).2)
  have reg (t) (ht : τ ≤ t) : ∃ g : G, g • ψ t ∈ K := ⟨σ t, (hσ t ht).1⟩
  obtain ⟨all, B, v⟩ := stay ψ sol (init ▸ h₂) reg kin
  obtain ⟨l, hl, tail, rate, u, hu, lim⟩ :=
    convergence_of_speed recovery limits cmp w.time sol reg
      ⟨_, n.dominates _⟩ v (kin.tendsto hc nn)
  have hs : Continuous size := by simpa only [one_smul] using basin.action 1
  have near : size l ≤ η/2 := le_of_tendsto (hs.continuousAt.tendsto.comp lim)
    ((hu.eventually (eventually_ge_atTop 0)).mono (fun _ ht => (all _ ht).le))
  exact ⟨ψ, init, sol, uniq, fun t ht => (all t ht).trans (half_lt_self he),
    l, hl, near.trans_lt (half_lt_self he), tail, rate⟩

omit [FirstCountableTopology H] in
/-- Corollary 8.5 for a trajectory with an arbitrary starting point.
Use the limit of one subsequence as the reference, and the small-ball
conclusion of the local stability theorem at that reference. -/
theorem unique_of_return (c : ContinuationEstimates.Cauchy m.criterionEquation) (sol : m.Solution φ (Ici 0))
    (hs : Continuous size) {base l : H} (hb : size base = 0)
    (rigid : ∀ y, size y ≤ 0 → y = base)
    (stay : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ h, size h ≤ ε →
      ∃ ψ, ψ 0 = h ∧ m.Solution ψ (Ici 0) ∧ ∀ t, 0 ≤ t → size (ψ t) < η)
    {u w : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hw : Tendsto w atTop atTop)
    (first : Tendsto (φ ∘ u) atTop (𝓝 base)) (other : Tendsto (φ ∘ w) atTop (𝓝 l)) :
    l = base := by
  apply rigid
  by_contra! pos
  obtain ⟨ε, he, control⟩ := stay _ (half_pos pos)
  obtain ⟨i, hi, small⟩ := ((hu.eventually (eventually_ge_atTop 0)).and
    ((hs.continuousAt.tendsto.comp first).eventually
      (gt_mem_nhds (hb.trans_lt he)))).exists
  obtain ⟨ψ, init, fresh, bound⟩ := control _ small.le
  have late : ∀ᶠ j in atTop, size (φ (w j)) ≤ size l / 2 := by
    filter_upwards [hw.eventually (eventually_ge_atTop (u i))] with j hj
    have old := solution_restrict c sol
      (show Ico (u i) (w j + 1) ⊆ Ici 0 from fun _ h => hi.trans h.1)
    have shift := c.translate φ (u i) (w j + 1) (u i) old
    rw [sub_self] at shift
    have localSol := solution_restrict c fresh
      (show Ico 0 (w j + 1 - u i) ⊆ Ici 0 from fun _ h => h.1)
    have time : w j - u i ∈ Ico 0 (w j + 1 - u i) := ⟨sub_nonneg.mpr hj, by linarith⟩
    have eq := c.overlap _ _ _ _ shift localSol (by simpa using init.symm) ⟨time, time⟩
    simp only [sub_add_cancel] at eq
    rw [eq]
    exact (bound _ time.1).le
  exact (half_lt_self pos).not_ge (le_of_tendsto (hs.continuousAt.tendsto.comp other) late)

end PCF.Flow.ParabolicTheory
