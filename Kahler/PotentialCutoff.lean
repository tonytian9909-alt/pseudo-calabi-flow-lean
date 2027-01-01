module

public import Kahler.PotentialRegular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Cutoff derivatives for a pair of Kähler potentials

The same point chart differentiates all cutoffs along the real direction
of a given flux. Its matrix density may be the ordinary, mixed or
background cofactor. The volume in the atlas is always the moving one.
The conversion to that volume is performed at the chosen point only.
-/

@[expose] public section
noncomputable section
namespace Kahler.PotentialAtlas
open ComplexHessian MatrixCalculus RealFlux PotentialChart ScalarHessian Matrix
open MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {ι κ M E V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MeasurableSpace M] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E}
  {f u b : M → ℝ} {F U : M → E → ℂ}
  {a : PotentialAtlas κ μ ν s} {q : M → E → M}

/-- The support is subordinate to the fixed chart, which has a local
inverse there. The point chart q only needs to be defined continuously
at its center. No flux occurs in these hypotheses. -/
structure Cutoffs (a : PotentialAtlas κ μ ν s) (q : M → E → M) : Prop where
  center : ∀ x, q x (s x).x = x
  cont : ∀ x, ContinuousAt (q x) (s x).x
  diff : ∀ i x, DifferentiableAt ℝ (a.χ i ∘ q x) (s x).x
  support : ∀ i, tsupport (a.χ i) ⊆ (a.chart i).region
  sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U
  change : ∀ i y, ∀ hy : y ∈ (a.chart i).U, let c := a.chart i
    let x := c.param y
    grad c.X c.Y (c.pull (a.χ i)) y = (c.change y hy).A *ᵥ
      grad (s x).X (s x).Y (complexify (a.χ i ∘ q x)) (s x).x

/-- A divergence-free density in the fixed charts, together with its
pointwise representation in normal frames. Only the former is differentiated. -/
structure Flux (a : PotentialAtlas κ μ ν s) where
  fixed : κ → V → Matrix ι ι ℂ
  point : M → E → Matrix ι ι ℂ
  regular : ∀ i, let c := a.chart i
    DensityOn c.X c.Y (fixed i) c.U
  change : ∀ i y, ∀ hy : y ∈ (a.chart i).U, let c := a.chart i
    let x := c.param y
    let A := (c.change y hy).A
    Aᴴ * fixed i y * A = ((‖A.det‖^2 : ℝ) : ℂ) • point x (s x).x

namespace Flux

def moving (a : PotentialAtlas κ μ ν s) (k : CofactorKind) : a.Flux where
  fixed i := k.field (a.chart i).g (a.chart i).g₀
  point x := k.field (s x).g (s x).g₀
  regular i := (a.chart i).densityOn k
  change i y hy := by
    let m := (a.chart i).change y hy
    dsimp only
    cases k with
    | ordinary => exact cofactor_change m.unit m.metric
    | mixed => exact mixedCofactor_change m.unit m.metric m.background

def background (a : PotentialAtlas κ μ ν s) : a.Flux where
  fixed i := cofactor (a.chart i).g₀
  point x := cofactor (s x).g₀
  regular i := by
    let c := a.chart i
    refine DensityOn.of_cofactor c.X c.Y c.isOpen
      ((smooth_complexify c.baseSmooth).of_le (by norm_num)) ?_
    intro y hy
    let m := c.change y hy
    apply (MetricChange.of_metric m.unit m.background).target_unit
    simp [NormalPair.g₀, (s (c.param y)).base]
  change i y hy := by
    let m := (a.chart i).change y hy
    exact cofactor_change m.unit m.background

/-- Green compatibility with a signed scalar multiplier b. The right
hand side uses the moving density even for the background cofactor. -/
def Weighted (d : a.Flux) (f b : M → ℝ) : Prop :=
  ∃ e : κ → M → ℝ, (∀ i, Continuous (e i)) ∧
    (∀ i x, x ∉ (a.chart i).region → e i x = 0) ∧
    (∀ i y, y ∈ (a.chart i).U → let c := a.chart i
      b (c.param y) * pair c.X c.Y (d.fixed i) (c.pull f) (a.χ i ∘ c.param) y =
        c.density y * e i (c.param y)) ∧
    ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ ∀ i, HasDerivAt (a.χ i ∘ γ) (e i x) 0

end Flux

namespace Cutoffs

/-- Replace the observable of a test by the cutoff using just the
change of its holomorphic covector. -/
theorem transforms (h : a.Cutoffs q) (i : κ) (t : (a.chart i).Transforms f u F U) :
    (a.chart i).Transforms f (a.χ i) F (fun x => complexify (a.χ i ∘ q x)) :=
  fun y hy => ⟨(t y hy).hessian, h.change i y hy, (t y hy).df⟩


/-- Divide by the moving density at the point before taking the
directional derivative. Multiplication by b does not require b to be positive. -/
theorem weighted (h : a.Cutoffs q) (d : a.Flux)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tf : ∀ i, (a.chart i).Transforms f u F U)
    (hb : ∀ i, ContinuousOn (b ∘ (a.chart i).param) (a.chart i).U) :
    d.Weighted f b := by
  let r := fun x => b x / (s x).density
  let B := fun x j l z => (r x : ℂ) * coeff (s x).X (s x).Y (d.point x) (F x) j l z
  let p := fun i x => pair (s x).X (s x).Y (d.point x) (F x) (a.χ i ∘ q x) (s x).x
  let e := fun i x => r x * p i x
  have curve (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧
      ∀ i, HasDerivAt (a.χ i ∘ γ) (e i x) 0 := by
    have he (i : κ) : (∑ j, ∑ l, dz ((s x).X l) ((s x).Y l) (complexify (a.χ i ∘ q x))
        (s x).x * B x j l (s x).x).re = e i x := by
      simp only [B, mul_left_comm _ (r x : ℂ), ← Finset.mul_sum, Complex.re_ofReal_mul]
      rfl
    obtain ⟨γ, hg, cg, hd⟩ := cutoff_curve (s x).X (s x).Y (B x) (χ := a.χ)
      (e := fun i => e i x) (h.cont x) (fun i => h.diff i x) he
    exact ⟨γ, hg.trans (h.center x), cg, hd⟩
  have zero (i : κ) (x : M) (hx : x ∉ tsupport (a.χ i)) : e i x = 0 := by
    obtain ⟨γ, hg, cg, hd⟩ := curve x
    exact Cutoff.derivative_zero (hg.symm ▸ hx) cg (hd i)
  have localPair (i : κ) (y : V) (hy : y ∈ (a.chart i).U) :
      let c := a.chart i
      b (c.param y) * pair c.X c.Y (d.fixed i) (c.pull f) (a.χ i ∘ c.param) y =
        c.density y * e i (c.param y) := by
    let c := a.chart i
    let x := c.param y
    let m := c.change y hy
    let lap := (d.point x (s x).x * gram (s x).X (s x).Y (F x) (s x).x).trace.re
    have t : Contractions (s x).X (s x).Y (d.point x) (F x)
        (complexify (a.χ i ∘ q x)) (s x).x 1 lap (p i x) := by
      constructor <;> rw [one_mul]
      rfl
    have hp := t.change (C' := d.fixed i) (h.transforms i (tf i) y hy)
      (d.change i y hy) (mul_one (‖m.A.det‖^2)).symm
    have hc : c.density y = ‖m.A.det‖^2 * (s x).density := m.density
    change b x * pair c.X c.Y (d.fixed i) (c.pull f) (a.χ i ∘ c.param) y =
      c.density y * (b x / (s x).density * p i x)
    rw [hp.real_pair (v := a.χ i ∘ c.param) EventuallyEq.rfl, hc]
    field_simp [(s x).density_pos.ne']
  refine ⟨e, ?_, fun i x hx => zero i x (mt (@h.support i x) hx), localPair, fun x => ?_⟩
  · intro i
    let c := a.chart i
    refine (h.sections i).continuous ?_ (zero i)
    have hd (y : V) (hy : y ∈ c.U) : ContinuousAt c.density y := by
      have hs := (smooth_complexify c.smooth).contDiffAt (c.isOpen.mem_nhds hy)
      exact (contDiffAt_det (contDiff_gram c.X c.Y hs (m := 2) (by norm_num))).continuousAt.re
    have hp (y : V) (hy : y ∈ c.U) :
        ContinuousAt ((b ∘ c.param) * pair c.X c.Y (d.fixed i) (c.pull f) (a.χ i ∘ c.param)) y := by
      have hn := c.isOpen.mem_nhds hy
      exact ((hb i).continuousAt hn).mul (continuousAt_pair c.X c.Y
        ((d.regular i).smooth.contDiffAt hn) ((smooth_complexify (hf i)).contDiffAt hn)
        (c.cutoff.contDiffAt hn))
    exact fun y hy => (continuousOn_of_density c.isOpen hd c.positive hp
      (e := e i ∘ c.param) (localPair i)).continuousAt (c.isOpen.mem_nhds hy)
  · obtain ⟨γ, hg, _, hd⟩ := curve x
    exact ⟨γ, hg, hd⟩

theorem compatible (h : a.Cutoffs q) (k : CofactorKind)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tf : ∀ i, (a.chart i).Transforms f u F U) : a.Compatible k f := by
  obtain ⟨e, ce, he, hp, curves⟩ := h.weighted (Flux.moving a k) hf tf
    (b := 1) (fun _ => continuousOn_const)
  exact ⟨e, ce, he, fun i y hy => (one_mul _).symm.trans (hp i y hy), curves⟩

theorem test (h : a.Cutoffs q) (k : CofactorKind)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tf : ∀ i, (a.chart i).Transforms f u F U) : a.Test k f u F U :=
  ⟨hf, tf, h.compatible k hf tf⟩

end Cutoffs
end Kahler.PotentialAtlas
