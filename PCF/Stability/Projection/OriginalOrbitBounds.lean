module

public import PCF.Stability.Projection.OrbitBounds
public import PCF.Stability.Projection.OriginalOrbitCompact
import Mathlib.Tactic.NormNum

/-! # A uniform version of Chen–Zheng Lemma 7.4

The radius is measured on the original form. Spatial norms use the
fixed inner unit balls. All Hölder exponents in [0,1] share a constant
at each order. Uniqueness modulo automorphisms is unnecessary.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory NormalizedChart Spatial

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {hb : b.Smooth}

namespace GlobalReferences
variable {β q : ℝ} (ref : GlobalReferences b hb β q) (hn : 0 < n)
  (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q) (hgap : β < 1 - 2 * (n : ℝ) / q)
include ref hn hd pos lt hq hgap

theorem orbit_bounds (lo : Kahler.External.DarvasLower b ν)
    (cs : b.ConstantScalar) (D : ℝ) : OrbitBounds b.onBalls D := by
  let r := a.ballRechart
  have crit : b.onBalls.ConstantScalar :=
    (r.constantScalar_iff b.represents_self b.onBalls.represents_self).mpr cs
  exact orbitBounds ν hd.onBalls hb.onBalls hn pos lt crit (ref.orbit_preserves hn hd ν pos lt)
    ((r.darvasLower_iff b ν).mpr lo) a.ballRefinement_inside a.ballRefinement_unit
    (ref.data hn hd ν pos lt hq hgap) (ref.estimates hn hd ν pos lt hq hgap) D

end GlobalReferences

variable {G : a.Form} (h : G.LocallyKahler)

theorem orbit_bounds_of_form (hn : 0 < n) (crit : G.ConstantScalar)
    (ref : GlobalReferences h.potential h.smooth) (hd : h.potential.BackgroundDistance)
    (distance : G.unitWedge.DarvasPathBound) (D : ℝ) : OrbitBounds h.potential.onBalls D := by
  let := hd.connected
  have cs := (h.constantScalar_iff h (u := h.potential) (fun _ _ hy => h.metric hy)).mp crit
  exact ref.orbit_bounds hn hd volume (by norm_num) (by norm_num)
    (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
    (darvasLower_of_form h hn distance) cs D

namespace OrbitBounds
variable {D : ℝ} {ρ : X → ℝ}
local notation "B" => Form.metric h.potential.onBalls
local notation "W" => h.atlas.ballRefinement

theorem transfer (mem : ρ ∈ G.orbitSlice 0) :
    ρ ∈ (B).orbitSlice 0 ∧ (B).distanceL1 0 ρ = G.distanceL1 0 ρ := by
  let r := h.atlas.ballRechart
  have eq := rechart_orbitSlice r (origin h.potential volume)
  have orbits : (B).orbitSlice 0 = G.orbitSlice 0 :=
    eq.trans (h.orbitSlice_eq (f := 0) (fun _ => contDiffOn_const))
  exact ⟨orbits.symm ▸ mem,(r.distanceL1 h.potential 0 ρ).trans (h.distanceL1_eq 0 ρ)⟩

theorem holder (bounds : OrbitBounds h.potential.onBalls D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ G.orbitSlice 0, G.distanceL2 0 ρ ≤ D →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i,
        Bound α (Metric.ball 0 1) (C * G.distanceL2 0 ρ) k ((W).localScalar ρ i) := by
  obtain ⟨A,ha,size⟩ := bounds.sizes (k+1)
  refine ⟨2*A,mul_pos zero_lt_two ha,fun ρ mem rad α hα upper i => ?_⟩
  obtain ⟨member,eq⟩ := transfer h mem
  have cmp := eq.trans_le (h.distanceL1_le_distanceL2 h.smoothPotential_zero mem.1.1)
  have smooth := member.1.1.charts
  have cap := size ρ member (cmp.trans rad)
  rw [mul_assoc]
  exact ((h.atlas.ballRefinement_unit.scalar smooth).holder hα upper i k).mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_left cmp ha.le)) zero_le_two)

end OrbitBounds
end PCF.Flow
