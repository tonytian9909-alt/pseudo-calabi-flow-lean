module

public import PCF.Equation.Charts.NormalizedChart
public import Kahler.ClassAction
public import Kahler.NormalizedMetric
public import Kahler.CoverJacobianBound

/-! # The contravariant action on the normalized space of potentials

Lift the pullback of each metric, then fix the energy of the potential.
Uniqueness of the representative proves the group law independently of
all chart extensions and choices of global additive constants.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {G : Type*} [Group G] [MulAction G X] (d : b.ClassAction G)

variable {σ : X → X} {u v : a.Potential} {φ : X → ℝ}

/-- Changing the representative chosen by the subtype preserves the metric. -/
theorem normalized_pull (p : u.MetricPull v σ) (s : a.SmoothScalar φ) (q : b.Represents v φ) :
    u.MetricPull ((family b ν).u (normalize ν a.cutoffs s q)) σ := by
  let z := normalize ν a.cutoffs s q
  let k := b.aubinMabuchi ν v φ
  have r := (family b ν).represents z
  have eq : (v.shift k).Represents ((family b ν).u z) 0 := by
    intro i y hy
    exact sub_eq_zero.mpr (sub_left_injective ((r i y hy).trans ((q.shift k) i y hy).symm))
  exact (p.shift k).change_target fun _ _ hy => eq.metric_eq_of_zero hy

include d in
theorem exists_pull (g : G) (h : State b ν) :
    ∃ k : State b ν, ((family b ν).u h).MetricPull ((family b ν).u k) (fun x => g⁻¹ • x) := by
  obtain ⟨v,φ,s,q,p⟩ := d.lift g⁻¹ ((family b ν).represents h) h.property.1
  exact ⟨_,normalized_pull ν p s q⟩

def pull (g : G) (h : State b ν) : State b ν :=
  (exists_pull ν d g h).choose

theorem pull_metric (g : G) (h : State b ν) :
    ((family b ν).u h).MetricPull ((family b ν).u (pull ν d g h)) (fun x => g⁻¹ • x) :=
  (exists_pull ν d g h).choose_spec

variable (hc : ConnectedSpace X)

omit [Nonempty X] in
include hc in
theorem pull_unique {h k : State b ν}
    (p : u.MetricPull ((family b ν).u h) σ) (q : u.MetricPull ((family b ν).u k) σ) :
    h = k := by
  let := hc
  exact Subtype.ext (((family b ν).represents h).eq_of_metric_eq_of_aubinMabuchi_eq ν
    ((family b ν).represents k) (p.same_target q)
    ((normalized b ν h).trans (normalized b ν k).symm))

/-- Left action on potentials, hence inverse precomposition on the base. -/
@[instance_reducible] def action : MulAction G (State b ν) where
  smul := pull ν d
  one_smul h := by
    have p := pull_metric ν d 1 h
    rw [show (fun x : X => (1 : G)⁻¹ • x) = id by ext; simp] at p
    exact pull_unique ν hc p ((family b ν).u h).metricPull_id
  mul_smul g k h := by
    have q := (pull_metric ν d k h).comp (d.hol k⁻¹) (d.hol g⁻¹)
      (pull_metric ν d g (pull ν d k h))
    have eq : ((fun x : X => k⁻¹ • x) ∘ (fun x => g⁻¹ • x)) =
        (fun x => (g * k)⁻¹ • x) := by
      funext x
      rw [Function.comp_apply, mul_inv_rev, mul_smul]
    rw [eq] at q
    exact pull_unique ν hc (pull_metric ν d (g * k) h) q

theorem pull_background (g : G) :
    b.MetricPull ((family b ν).u (pull ν d g (origin b ν))) (fun x => g⁻¹ • x) := by
  have base : b.Represents ((family b ν).u (origin b ν)) 0 :=
    (family b ν).represents _
  intro i j y hy hz
  rw [pull_metric ν d g (origin b ν) hy hz]
  have src : a.inCharts (fun x => g⁻¹ • x) i j y ∈ (a.e j).source :=
    (a.e j).map_target hz
  rw [base.metric_eq_of_zero src]

include hc in
theorem pull_class (g : G) (h : State b ν) :
    ∃ k : ℝ, ∀ x, (pull ν d g h).val x =
      (pull ν d g (origin b ν)).val x + h.val (g⁻¹ • x) - k := by
  let z := pull ν d g (origin b ν)
  let σ := fun x : X => g⁻¹ • x
  obtain ⟨v,q,p⟩ := (pull_background ν d g).exists_representative (d.hol g⁻¹)
    ((family b ν).represents h)
  have s : a.SmoothScalar (z.val + h.val ∘ σ) :=
    fun i => (z.property.1 i).add ((d.hol g⁻¹).regular le_rfl h.property.1 i)
  have r : b.Represents v (z.val + h.val ∘ σ) := ((family b ν).represents z).add q
  have eq := pull_unique ν hc (pull_metric ν d g h) (normalized_pull ν p s r)
  refine ⟨b.aubinMabuchi ν v (z.val + h.val ∘ σ), fun x => ?_⟩
  rw [eq]
  rfl

end PCF.Flow.NormalizedChart
