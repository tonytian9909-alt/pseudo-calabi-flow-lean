module

public import Kahler.PerturbedForm
public import Kahler.JointHessian
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Jointly continuous families of Hermitian forms on a complex cover

Continuity refers to the chart coefficients, with no time derivatives.
In particular parameter spaces can be closed intervals or subsets of a
Banach space. A test smooth on a time set has a jointly continuous
spatial Hessian even at its endpoints.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff

variable {ι κ M A : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [TopologicalSpace A] {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

namespace Form

/-- Pointwise positivity needs no derivatives of the coefficient matrices. -/
def Positive (G : a.Form) : Prop :=
  ∀ i y, y ∈ (a.e i).source → (G.coeff i y).PosDef

theorem pair_chart (G D E : a.Form) {i : κ} {y : W} (hy : y ∈ (a.e i).source) :
    G.pair D E (a.e i y) = relativePair (G.coeff i y) (D.coeff i y) (E.coeff i y) := by
  have hj := a.mem (a.e i y)
  exact (relativePair_change (a.tr_unit hy hj) (G.change hy hj) (D.change hy hj)
    (E.change hy hj)).symm

def Joint (T : A → a.Form) : Prop :=
  ∀ i t y, y ∈ (a.e i).source →
    ContinuousAt (fun z : A × W => (T z.1).coeff i z.2) (t,y)

theorem Joint.const (T : a.Form) : Joint (fun _ : A => T) := by
  intro i t y hy
  exact ((T.cont i).continuousAt ((a.e i).open_source.mem_nhds hy)).comp
    (f := Prod.snd) continuousAt_snd

variable {T U : A → a.Form} {g : A → a.Potential}

theorem Joint.add (h : Joint T) (k : Joint U) : Joint (fun t => (T t).add (U t)) :=
  fun i t y hy => (h i t y hy).add (k i t y hy)

theorem Joint.diff (h : Joint T) (k : Joint U) : Joint (fun t => (T t).diff (U t)) :=
  fun i t y hy => (h i t y hy).sub (k i t y hy)

omit [DecidableEq ι] in
private theorem descend {f : A × M → ℝ} (v : κ → A × W → ℝ)
    (h : ∀ i t y, y ∈ (a.e i).source → ContinuousAt (v i) (t,y))
    (e : ∀ i t y, y ∈ (a.e i).source → f (t,a.e i y) = v i (t,y)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨i,hi⟩ := a.covers x
  let c := (OpenPartialHomeomorph.refl A).prod (a.e i)
  have m : (t,x) ∈ c.target := ⟨mem_univ _,hi⟩
  rw [c.continuousAt_iff_continuousAt_comp_right m]
  refine (h i t _ ((a.e i).map_target hi)).congr ?_
  filter_upwards [c.open_source.mem_nhds (c.map_target m)] with z hz
  exact (e i z.1 z.2 hz.2).symm

private theorem pair_at {G D E : A → Matrix ι ι ℂ} {x : A} (h : ContinuousAt G x)
    (d : ContinuousAt D x) (e : ContinuousAt E x) (unit : IsUnit (G x).det) :
    ContinuousAt (fun z => relativePair (G z) (D z) (E z)) x := by
  have inv := contDiff_inv (g := id) (n := 1) contDiffAt_id unit
  have c := inv.continuousAt.comp (f := G) h
  exact continuousAt_trace_re (((c.mul d).mul c).mul e)

private theorem log_at {G : A → Matrix ι ι ℂ} {x : A} (h : ContinuousAt G x)
    (pos : 0 < (G x).det) :
    ContinuousAt (fun z => Real.log (G z).det.re) x := by
  have det := contDiffAt_det (n := 1) (g := id) (x := G x) contDiffAt_id
  have c := det.continuousAt.comp (f := G) h
  exact (Complex.continuous_re.continuousAt.comp c).log (Complex.pos_iff.mp pos).1.ne'

theorem Joint.metric_at (hg : Joint (fun t => metric (g t))) {i : κ} (t : A)
    {y : W} (hy : y ∈ (a.e i).source) :
    ContinuousAt (fun z : A × W => (g z.1).metric i z.2) (t,y) :=
  hg i t y hy

theorem Joint.pair {G D E : A → a.Form} (hg : Joint G) (hp : ∀ t, (G t).Positive)
    (h : Joint D) (k : Joint E) :
    Continuous (fun z : A × M => (G z.1).pair (D z.1) (E z.1) z.2) := by
  refine descend (a := a) (fun i z => relativePair ((G z.1).coeff i z.2)
    ((D z.1).coeff i z.2) ((E z.1).coeff i z.2)) ?_
    (fun i t y hy => (G t).pair_chart (D t) (E t) hy)
  intro i t y hy
  exact pair_at (hg i t y hy) (h i t y hy) (k i t y hy)
    (isUnit_iff_ne_zero.mpr (hp t i y hy).det_pos.ne')

theorem Positive.continuous_pair {G : a.Form} (hp : G.Positive) (D E : a.Form) :
    Continuous (G.pair D E) := by
  have c := (Joint.const (A := Unit) G).pair (fun _ => hp) (Joint.const D) (Joint.const E)
  have i : Continuous (fun x : M => ((),x)) := continuous_const.prodMk continuous_id
  have s := c.comp i
  exact s

theorem Joint.contraction (hg : Joint (fun t => metric (g t))) (h : Joint T) (k : Joint U) :
    Continuous (fun z : A × M => (T z.1).contraction (U z.1) (g z.1) z.2) :=
  hg.pair (fun t => (g t).positive) h k

theorem Joint.ratio (hg : Joint (fun t => metric (g t))) (b : a.Potential) :
    Continuous (fun z : A × M => b.ratio (g z.1) z.2) := by
  refine descend (a := a) (fun i z => Real.log ((g z.1).metric i z.2).det.re -
      Real.log (b.metric i z.2).det.re) ?_ (fun _ t _ hy => b.ratio_log (g t) hy)
  intro i t y hy
  have c : Joint (fun _ : A => metric b) := Joint.const _
  exact (log_at (hg.metric_at t hy) ((g t).metric_det_pos hy)).sub
    (log_at (c.metric_at t hy) (b.metric_det_pos hy))

theorem Joint.metric_of_hessian {φ : A → M → ℝ} {b : a.Potential}
    (h : ∀ t, b.Represents (g t) (φ t))
    (jet : ∀ i t y, y ∈ (a.e i).source →
      ContinuousAt (fun z : A × W => a.hessian (φ z.1) i z.2) (t,y)) :
    Joint (fun t => metric (g t)) := by
  intro i t y hy
  have base := Joint.metric_at (g := fun _ : A => b) (Joint.const _) t hy
  refine (base.add (jet i t y hy)).congr ?_
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.eventually_mem hy)]
    with z hz
  change b.metric i z.2 + a.hessian (φ z.1) i z.2 = (g z.1).metric i z.2
  rw [hessian, (h z.1).gram hz, add_sub_cancel]

end Form

section Tests
variable {J : Set ℝ} {u : ℝ → M → ℝ}

/-- Smoothness in the ambient charts up to the given parameter set. -/
def SmoothFamily (a : ComplexCover ι κ M) (J : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => u z.1 (a.e i z.2)) (J ×ˢ (a.e i).source)

/-- Spatial tests obtained by fixing the time, including the endpoints. -/
def SmoothFamily.slice (h : a.SmoothFamily J u) (t : J) : a.Test4 :=
  ⟨u t, fun i => ((h i).comp (f := fun y => (t.val,y))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨t.property,hy⟩)).of_le (by simp)⟩

theorem SmoothFamily.joint (h : a.SmoothFamily J u) :
    Form.Joint (fun t => Form.testHess (h.slice t)) := by
  intro i t y hy
  change ContinuousAt (fun z : J × W => a.hessian (u z.1.val) i z.2) (t,y)
  have c := (joint_hessian (a := a) (U := u) (I := J) h i).continuousOn
  have k : Continuous (fun z : J × W => (z.1.val,z.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have d := c.comp (s := (univ : Set J) ×ˢ (a.e i).source)
    k.continuousOn (fun z hz => ⟨z.1.property,hz.2⟩)
  have m : (t,y) ∈ (univ : Set J) ×ˢ (a.e i).source := ⟨mem_univ _,hy⟩
  exact d.continuousAt ((isOpen_univ.prod (a.e i).open_source).mem_nhds m)

end Tests
end Kahler.ComplexCover
