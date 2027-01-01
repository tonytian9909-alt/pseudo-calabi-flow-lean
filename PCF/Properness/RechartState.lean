module

public import PCF.Properness.NormalizedDistance
public import PCF.Properness.OrbitEquivalence
public import Kahler.RechartRigidity
public import Kahler.RechartClass
public import Kahler.PathDistance.RechartD1

/-! # Intrinsic properness of the normalized Mabuchi functional

This file concerns static potentials. It makes no use of a solution of
the evolution equation, the spectrum, or the continuation argument.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory PCF.Estimates

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- Refinement fixes every scalar representative, including its additive constant. -/
def rechartState {J : Type*} [Fintype J] (r : a.Rechart J) (b : a.Potential) :
    State b ν ≃ State (r.pull b) ν where
  toFun h := ⟨h.val,(r.energy_iff ν b h.val 0).mpr h.property⟩
  invFun h := ⟨h.val,(r.energy_iff ν b h.val 0).mp h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CompactSpace X] [Nonempty X] in
theorem rechart_mabuchi {J : Type*} [Fintype J] (r : a.Rechart J) (h : State b ν) :
    (r.pull b).mabuchi ν ((family (r.pull b) ν).u (rechartState ν r b h)) h.val =
      b.mabuchi ν ((family b ν).u h) h.val :=
  r.mabuchi_of_represents ν ((family b ν).represents h)
    ((family (r.pull b) ν).represents (rechartState ν r b h))

variable {J : Type*} [Fintype J] (r : a.Rechart J)

omit [CompactSpace X] [Nonempty X] in
theorem rechart_cscK (h : State b ν) :
    ((family (r.pull b) ν).u (rechartState ν r b h)).ConstantScalar ↔
      ((family b ν).u h).ConstantScalar :=
  r.constantScalar_iff ((family b ν).represents h)
    ((family (r.pull b) ν).represents (rechartState ν r b h))

/-- The isometry uses the ambient distance, permitting arbitrary smooth
intermediate representatives in both charts. -/
theorem rechart_dist (h k : State b ν) :
    letI := pathMetric b ν
    letI := pathMetric (r.pull b) ν
    dist (rechartState ν r b h) (rechartState ν r b k) = dist h k :=
  r.darvasDistance b ν h.val k.val

variable (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
  (hc : ConnectedSpace X)

/-- Sequential properness with its lower bound on the original zero-energy
slice. Only a pseudodistance is used here, independently of the Darvas
comparison theorem. -/
def IsProper (b : a.Potential)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (hc : ConnectedSpace X) : Prop :=
  letI := pathMetric b ν
  letI := action ν (b.aut₀Action preserves) hc
  ProperModulo a.Aut₀ (origin b ν) (fun h => b.mabuchi ν ((family b ν).u h) h.val)

theorem rechart_action (g : a.Aut₀) (h : State b ν) :
    letI := action ν (b.aut₀Action preserves) hc
    letI := action ν ((r.pull b).aut₀Action ((r.aut₀_preserves_iff b).mpr preserves)) hc
    rechartState ν r b (g • h) = r.aut₀Equiv g • rechartState ν r b h := by
  let d := b.aut₀Action preserves
  let d' := (r.pull b).aut₀Action ((r.aut₀_preserves_iff b).mpr preserves)
  let e := rechartState ν r b
  have p := r.metricPull_of_represents (d.hol g⁻¹)
    ((family b ν).represents h) ((family b ν).represents (pull ν d g h))
    ((family (r.pull b) ν).represents (e h))
    ((family (r.pull b) ν).represents (e (pull ν d g h))) (pull_metric ν d g h)
  have q := pull_metric ν d' (r.aut₀Equiv g) (e h)
  simp only [← map_inv,r.aut₀Equiv_smul] at q
  exact pull_unique ν hc p q

theorem rechart_orbit (h : State b ν) :
    letI := pathMetric b ν
    letI := pathMetric (r.pull b) ν
    letI := action ν (b.aut₀Action preserves) hc
    letI := action ν ((r.pull b).aut₀Action ((r.aut₀_preserves_iff b).mpr preserves)) hc
    orbitDist r.atlas.Aut₀ (origin (r.pull b) ν) (rechartState ν r b h) =
      orbitDist a.Aut₀ (origin b ν) h := by
  let := pathMetric b ν
  let := pathMetric (r.pull b) ν
  let := action ν (b.aut₀Action preserves) hc
  let := action ν ((r.pull b).aut₀Action ((r.aut₀_preserves_iff b).mpr preserves)) hc
  exact orbitDist_equiv r.aut₀Equiv (rechartState ν r b) (rechart_action ν r preserves hc)
    (rechart_dist ν r (origin b ν)) h

theorem rechart_proper :
    IsProper ν (r.pull b) ((r.aut₀_preserves_iff b).mpr preserves) hc ↔ IsProper ν b preserves hc := by
  let := pathMetric b ν
  let := pathMetric (r.pull b) ν
  let := action ν (b.aut₀Action preserves) hc
  let := action ν ((r.pull b).aut₀Action ((r.aut₀_preserves_iff b).mpr preserves)) hc
  exact properModulo_iff_of_orbit (rechartState ν r b) (rechart_orbit ν r preserves hc)
    (rechart_mabuchi ν r)

end PCF.Flow.NormalizedChart
