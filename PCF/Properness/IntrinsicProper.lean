module

public import PCF.Properness.RechartState

/-! # Properness on the zero-energy slice before constructing the action

Tian–Zheng (6.6) and Definition 6.1. Take the ambient path distance to
the normalized potentials whose metrics are inverse pullbacks. One
candidate always comes from the identity map. No closest point, class
preservation theorem or analytic estimate enters the definition.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory PCF.Estimates Filter

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- Both endpoints lie on the energy slice. The metric equality is
imposed only on chart sources. -/
def metricOrbit (h : State b ν) : Set (State b ν) :=
  {k | ∃ g : a.Aut₀, ((family b ν).u h).MetricPull ((family b ν).u k) (fun x => g⁻¹ • x)}

/-- The relation is independent of the local representatives of both endpoints. -/
theorem mem_metricOrbit_iff {h k : State b ν} {u v : a.Potential}
    (p : b.Represents u h.val) (q : b.Represents v k.val) :
    k ∈ metricOrbit h ↔ ∃ g : a.Aut₀, u.MetricPull v (fun x => g⁻¹ • x) := by
  have ph := (family b ν).represents h
  have pk := (family b ν).represents k
  exact ⟨fun ⟨g,e⟩ => ⟨g,e.congr_zero (p.zero_of_same ph) (q.zero_of_same pk)⟩,
    fun ⟨g,e⟩ => ⟨g,e.congr_zero (ph.zero_of_same p) (pk.zero_of_same q)⟩⟩

theorem self_mem_metricOrbit (h : State b ν) : h ∈ metricOrbit h := by
  refine ⟨1,?_⟩
  rw [show (fun x : X => (1 : a.Aut₀)⁻¹ • x) = id by ext; simp]
  exact ((family b ν).u h).metricPull_id

/-- The path between zero and the endpoint may leave the energy slice. -/
def metricOrbitDist (h : State b ν) : ℝ :=
  sInf ((fun k : State b ν => b.darvasDistance ν 0 k.val) '' metricOrbit h)

/-- There is no empty infimum. Every lower bound is tested on all
normalized representatives of the inverse pullbacks. -/
theorem le_metricOrbitDist_iff (h : State b ν) (R : ℝ) :
    R ≤ metricOrbitDist h ↔ ∀ k ∈ metricOrbit h, R ≤ b.darvasDistance ν 0 k.val := by
  unfold metricOrbitDist
  constructor
  · intro le k hk
    refine le.trans (csInf_le ⟨0,?_⟩ (Set.mem_image_of_mem _ hk))
    rintro _ ⟨z,_,rfl⟩
    exact b.darvas_nonneg ν 0 z.val
  · intro lower
    refine le_csInf ⟨_,Set.mem_image_of_mem _ (self_mem_metricOrbit h)⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    exact lower z hz

theorem metricOrbitDist_bounds (h : State b ν) :
    0 ≤ metricOrbitDist h ∧ metricOrbitDist h ≤ b.darvasDistance ν 0 h.val :=
  ⟨(le_metricOrbitDist_iff h 0).mpr fun k _ => b.darvas_nonneg ν 0 k.val,
    (le_metricOrbitDist_iff h _).mp le_rfl h (self_mem_metricOrbit h)⟩

/-- Mabuchi energy bounded below on the entire zero-energy slice and
tending to infinity along sequences escaping modulo automorphisms. -/
def ProperEnergy (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  let M := fun h : State b ν => b.mabuchi ν ((family b ν).u h) h.val
  (∃ L : ℝ, ∀ h, L ≤ M h) ∧
    ∀ φ : ℕ → State b ν, Tendsto (fun i => metricOrbitDist (φ i)) atTop atTop →
      Tendsto (fun i => M (φ i)) atTop atTop

section Refinement

variable (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {J : Type*} [Fintype J] (r : a.Rechart J)

theorem rechart_mem_metricOrbit (h k : State b ν) :
    rechartState ν r b k ∈ metricOrbit (rechartState ν r b h) ↔ k ∈ metricOrbit h := by
  have p := (family b ν).represents h
  have q := (family b ν).represents k
  rw [mem_metricOrbit_iff (r.represents p) (r.represents q),
    r.aut₀Equiv.surjective.exists]
  refine exists_congr fun g => ?_
  simp only [← map_inv,r.aut₀Equiv_smul]
  exact r.metricPull_iff ((a.aut₀_complex g⁻¹).mapsHolomorphically
    (e := MulAction.toPerm g⁻¹) (a.aut₀_complex (g⁻¹)⁻¹))

theorem rechart_metricOrbitDist (h : State b ν) :
    metricOrbitDist (rechartState ν r b h) = metricOrbitDist h := by
  unfold metricOrbitDist
  congr 1
  ext t
  rw [Set.mem_image,Set.mem_image,(rechartState ν r b).surjective.exists]
  refine exists_congr fun k => ?_
  rw [rechart_mem_metricOrbit]
  exact and_congr_right fun _ => iff_of_eq (congrArg (· = t) (r.darvasDistance b ν 0 k.val))

/-- Neither class preservation nor the Poincaré bound is needed to
transport the original hypothesis to a finer atlas. -/
theorem rechart_properEnergy : ProperEnergy (r.pull b) ν ↔ ProperEnergy b ν := by
  let e := rechartState ν r b
  let M := fun h : State b ν => b.mabuchi ν ((family b ν).u h) h.val
  let N := fun h : State (r.pull b) ν => (r.pull b).mabuchi ν ((family (r.pull b) ν).u h) h.val
  have energy (h : State b ν) : N (e h) = M h := rechart_mabuchi ν r h
  have orbit (h : State b ν) : metricOrbitDist (e h) = metricOrbitDist h :=
    rechart_metricOrbitDist ν r h
  apply and_congr
  · refine exists_congr fun L => ?_
    rw [e.surjective.forall]
    exact forall_congr' fun h => iff_of_eq (congrArg (L ≤ ·) (energy h))
  · rw [(Equiv.arrowCongr (Equiv.refl ℕ) e).surjective.forall]
    refine forall_congr' fun φ => ?_
    change (Tendsto (fun i => metricOrbitDist (e (φ i))) atTop atTop →
      Tendsto (fun i => N (e (φ i))) atTop atTop) ↔ _
    simp_rw [energy,orbit]
    rfl

end Refinement

variable [Nonempty X] (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
  (hc : ConnectedSpace X)

/-- With the group action constructed, the two orbit distances agree
exactly, without assuming the orbit is closed. -/
theorem metricOrbitDist_eq_orbitDist (h : State b ν) :
    letI := pathMetric b ν
    letI := action ν (b.aut₀Action preserves) hc
    metricOrbitDist h = orbitDist a.Aut₀ (origin b ν) h := by
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hc
  have pull := fun g => pull_metric ν (b.aut₀Action preserves) g h
  apply le_antisymm
  · exact le_ciInf fun g => (le_metricOrbitDist_iff h _).mp le_rfl (g • h) ⟨g,pull g⟩
  · apply (le_metricOrbitDist_iff h _).mpr
    rintro k ⟨g,hg⟩
    rw [pull_unique ν hc hg (pull g)]
    exact orbitDist_le a.Aut₀ (origin b ν) h g

theorem properEnergy_iff_isProper : ProperEnergy b ν ↔ IsProper ν b preserves hc := by
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hc
  constructor
  · rintro ⟨lower,div⟩
    refine ⟨lower,fun φ h => div φ ?_⟩
    simpa only [metricOrbitDist_eq_orbitDist ν preserves hc] using h
  · intro proper
    refine ⟨proper.lower,fun φ h => proper.proper φ ?_⟩
    simpa only [metricOrbitDist_eq_orbitDist ν preserves hc] using h

end PCF.Flow.NormalizedChart
