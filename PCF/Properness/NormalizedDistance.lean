module

public import PCF.Properness.NormalizedAction
public import Kahler.PathDistance.D1Pull
public import Kahler.PathDistance.D1Comparison

/-! # Ambient path distance on the energy slice

Restriction to the normalized slice is made after taking the infimum.
Thus the path between normalized endpoints need not itself have energy
zero. Darvas's lower estimate gives separation on the slice.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

omit [CompactSpace X] [Nonempty X] in
theorem darvasPoint (h : State b ν) : b.DarvasPoint h.val :=
  ⟨h.property.1,_, (family b ν).represents h⟩

@[instance_reducible] def pathMetric : PseudoMetricSpace (State b ν) where
  dist f g := b.darvasDistance ν f.val g.val
  dist_self f := b.darvas_diag ν f.val
  dist_comm f g := b.darvas_symm ν f.val g.val
  dist_triangle f g h :=
    b.darvas_triangle ν (darvasPoint b ν f) (darvasPoint b ν g) (darvasPoint b ν h)

/-- The topology used for properness is defined by the ambient path
distance. Strong Hölder convergence uses a separate topology. -/
@[instance_reducible] def metric (lo : Kahler.External.DarvasLower b ν) :
    MetricSpace (State b ν) where
  toPseudoMetricSpace := pathMetric b ν
  eq_of_dist_eq_zero {f g} h := by
    have hf := darvasPoint b ν f
    have hg := darvasPoint b ν g
    exact Subtype.ext (lo.separates hf hg ((b.smoothDistance_eq ν hf hg).trans h))

/-- Use the same alpha invariant as in the finite-time estimates. -/
theorem darvas (lo : Kahler.External.DarvasLower b ν)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) (a.UpperTest b.metric)) :
    Kahler.External.Darvas (fun h : State b ν => ∫ x, h.val x ∂b.probability ν)
      (fun h => b.darvasDistance ν 0 h.val) :=
  ComplexCover.Potential.darvas_comparison lo alpha.admissible Subtype.val (family b ν).u
    (family b ν).represents (fun h => h.property.1) (normalized b ν)

variable {b} {G : Type*} [Group G] [MulAction G X] (d : b.ClassAction G)
  (hc : ConnectedSpace X)

/-- Equation (6.7) follows from (6.6) and preservation of the moving
tangent length. The metric and its topology are local to this statement. -/
theorem isometry
    (pot : ∀ g : G, ∀ h : State b ν, ∀ x, (pull ν d g h).val x =
      (pull ν d g (origin b ν)).val x + h.val (g⁻¹ • x)) :
    letI := pathMetric b ν
    letI := action ν d hc
    ∀ g : G, ∀ f h : State b ν, dist (g • f) (g • h) = dist f h := by
  let := pathMetric b ν
  let := action ν d hc
  have le (g : G) (f h : State b ν) : dist (g • f) (g • h) ≤ dist f h := by
    let z := pull ν d g (origin b ν)
    have eq (u : State b ν) : (g • u).val = z.val + u.val ∘ (fun x => g⁻¹ • x) :=
      funext (pot g u)
    change b.darvasDistance ν (g • f).val (g • h).val ≤ b.darvasDistance ν f.val h.val
    rw [eq f,eq h]
    exact (pull_background ν d g).darvas_le ν (d.hol g⁻¹) (MulAction.bijective g⁻¹)
      ((family b ν).represents z) z.property.1 (darvasPoint b ν f) (darvasPoint b ν h)
  intro g f h
  exact le_antisymm (le g f h)
    (by simpa only [inv_smul_smul] using le g⁻¹ (g • f) (g • h))

end PCF.Flow.NormalizedChart
