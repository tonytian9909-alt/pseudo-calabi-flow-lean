module

public import Kahler.PathDistance.D1Regularity
public import Kahler.CoverPotentialPull
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The ambient Darvas distance between smooth Kähler potentials

The affine segment joins any two admissible endpoints. This gives the
nonempty set of lengths needed for the triangle inequality. The resulting
distance has no separation assumption and no choice of minimizing path.
-/
@[expose] public section
noncomputable section
namespace Kahler

/-- A vertex map preserving the length of every edge preserves the length
of each chain. The map need not be surjective. -/
theorem Chain.map {X Y : Type*} {w : X → X → ℝ → Prop} {v : Y → Y → ℝ → Prop}
    {x y : X} {r : ℝ} (p : Chain w x y r) (F : X → Y)
    (edge : ∀ x y r, w x y r → v (F x) (F y) r) :
    Chain v (F x) (F y) r := by
  induction p with
  | refl => exact .refl _
  | edge hr e => exact .edge hr (edge _ _ _ e)
  | reverse _ ih => exact ih.reverse
  | append _ _ ih jh => exact ih.append jh

namespace ComplexCover.Potential
open Set MeasureTheory
open scoped ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} (b : a.Potential) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
  {f g h : X → ℝ}

namespace DarvasPath

omit [CompactSpace X] [Nonempty X] in
theorem chain {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
    (p : b.DarvasPath ν) (start : p.φ 0 = f) (finish : p.φ 1 = g) :
    Chain (b.darvasEdge ν) f g p.length :=
  .edge p.nonneg ⟨p,start,finish,rfl⟩

theorem length_le {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
    (p : b.DarvasPath ν) {C : ℝ} (bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |p.velocity t x| ≤ C) :
    p.length ≤ C := by
  have estimate (t : ℝ) (ht : t ∈ Icc 0 1) :
      (∫ x, |p.velocity t x| ∂(p.u t).probability ν) ≤ C := by
    have h := (p.continuous_velocity ht).abs.integrable_of_hasCompactSupport
      (μ := (p.u t).probability ν) (HasCompactSupport.of_compactSpace _)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono h (integrable_const C) (bound t ht)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, length] using
    intervalIntegral.integral_mono_on zero_le_one p.integrable (intervalIntegrable_const (c := C))
      estimate

end DarvasPath

/-- Straight segments live in the ambient space. The constant speed is
the endpoint difference, without an extra normalization term. -/
theorem darvas_affine_with {u v : a.Potential} (uf : b.Represents u f) (vg : b.Represents v g)
    (sf : a.SmoothScalar f) (sg : a.SmoothScalar g) :
    ∃ p : b.DarvasPath ν, p.φ 0 = f ∧ p.φ 1 = g ∧ p.u = u.segment v ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.velocity t = g - f := by
  let φ := fun t : ℝ => f + t • (g - f)
  have reg (i : κ) : ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => φ z.1 (a.e i z.2))
      (Icc (0 : ℝ) 1 ×ˢ (a.e i).source) := by
    let D := Icc (0 : ℝ) 1 ×ˢ (a.e i).source
    have F := (sf i).comp (contDiffOn_snd (s := D)) (fun _ hz => hz.2)
    have G := (sg i).comp (contDiffOn_snd (s := D)) (fun _ hz => hz.2)
    exact F.add (contDiffOn_fst.mul (G.sub F))
  let p := DarvasPath.of_smooth b ν φ (u.segment v) (fun _ ht => uf.add ((uf.diff vg).segment ht)) reg
  refine ⟨p,?_,?_,rfl,fun t ht => ?_⟩
  · change f + (0:ℝ) • (g - f) = f
    rw [zero_smul,add_zero]
  · change f + (1:ℝ) • (g - f) = g
    rw [one_smul,add_sub_cancel]
  · funext x
    have d : HasDerivWithinAt (fun s => φ s x) ((g - f) x) (Icc 0 1) t := by
      simpa only [φ,Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        (((hasDerivAt_id' t).mul_const ((g - f) x)).const_add (f x)).hasDerivWithinAt
    exact d.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

theorem darvas_affine (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) :
    ∃ p : b.DarvasPath ν, p.φ 0 = f ∧ p.φ 1 = g ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.velocity t = g - f := by
  obtain ⟨sf,u,uf⟩ := hf
  obtain ⟨sg,v,vg⟩ := hg
  obtain ⟨p,s,e,_,vel⟩ := b.darvas_affine_with ν uf vg sf sg
  exact ⟨p,s,e,vel⟩

theorem darvas_linked (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) :
    ∃ r, Chain (b.darvasEdge ν) f g r := by
  obtain ⟨p,start,finish,_⟩ := b.darvas_affine ν hf hg
  exact ⟨p.length,p.chain start finish⟩

/-- No derivative or background geometry constant occurs in this bound. -/
theorem darvas_le_of_bound (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) {C : ℝ}
    (bound : ∀ x, |g x - f x| ≤ C) : b.darvasDistance ν f g ≤ C := by
  obtain ⟨p,start,finish,vel⟩ := b.darvas_affine ν hf hg
  refine (p.chain start finish).distance_le.trans (p.length_le fun t ht x => ?_)
  rw [vel t ht]
  exact bound x

theorem darvas_triangle (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) (hh : b.DarvasPoint h) :
    b.darvasDistance ν f h ≤ b.darvasDistance ν f g + b.darvasDistance ν g h := by
  refine sub_le_iff_le_add.mp (le_csInf (b.darvas_linked ν hf hg) fun r p =>
    sub_le_iff_le_add.mpr ?_)
  refine sub_le_iff_le_add'.mp (le_csInf (b.darvas_linked ν hg hh) fun s q =>
    sub_le_iff_le_add'.mpr ?_)
  exact (Chain.append p q).distance_le

/-- Apply this to both the forward and the inverse action to get equality. -/
theorem darvas_le_of_map (hf : b.DarvasPoint f) (hg : b.DarvasPoint g)
    (F : (X → ℝ) → X → ℝ)
    (edge : ∀ u v r, b.darvasEdge ν u v r → b.darvasEdge ν (F u) (F v) r) :
    b.darvasDistance ν (F f) (F g) ≤ b.darvasDistance ν f g := by
  exact le_csInf (b.darvas_linked ν hf hg) fun _ p => (Chain.map p F edge).distance_le

end ComplexCover.Potential
end Kahler
