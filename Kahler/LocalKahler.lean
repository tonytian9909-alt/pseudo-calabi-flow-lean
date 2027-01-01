module

public import Kahler.FormPotential
public import Kahler.CoverCompatibility
public import Kahler.RechartDescent
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Constructing a finite Kähler cover from pointwise local primitives

Restrict the original parametrizations to open sets supporting primitives
before extracting a finite subcover. The original coordinate maps and
transition Jacobians are unchanged. Scalar perturbations start on the
original cover and use the same selected charts for every initial value.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form.LocallyKahler
open Set Matrix ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
local notation "W" => (ι → ℂ)

def domain (x : M) : Set W := (h.primitive _ _ (a.point_mem x)).choose

def localPotential (x : M) : W → ℝ := (h.primitive _ _ (a.point_mem x)).choose_spec.choose

theorem data (x : M) :
    IsOpen (h.domain x) ∧ a.point x ∈ h.domain x ∧ h.domain x ⊆ (a.e (a.index x)).source ∧
      ContDiffOn ℝ ∞ (h.localPotential x) (h.domain x) ∧
      EqOn (gram X Y (complexify (h.localPotential x))) (G.coeff (a.index x)) (h.domain x) :=
  (h.primitive _ _ (a.point_mem x)).choose_spec.choose_spec

def chart (x : M) : OpenPartialHomeomorph W M :=
  (a.e (a.index x)).restrOpen (h.domain x) (h.data x).1

theorem center (x : M) : x ∈ (h.chart x).target :=
  ⟨a.mem x,(h.data x).2.1⟩

variable [CompactSpace M]

theorem finite_cover :
    ∃ s : Finset M, ∀ x : M, ∃ i : s, x ∈ (h.chart i.val).target := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (h.chart x).target) (fun x => (h.chart x).open_target)
    (fun x _ => mem_iUnion.mpr ⟨x,h.center x⟩)
  refine ⟨s,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

def centers : Finset M := h.finite_cover.choose

def old (i : h.centers) : κ := a.index i.val

def atlas : ComplexCover ι ↥h.centers M where
  e i := h.chart i.val
  covers := h.finite_cover.choose_spec
  transition i j y hi hj := a.transition (h.old i) (h.old j) y hi.1 hj.1

variable {i : h.centers} {y : ι → ℂ}

theorem apply (i : h.centers) (y : W) : h.atlas.e i y = a.e (h.old i) y := rfl

theorem mem (hy : y ∈ (h.atlas.e i).source) : y ∈ (a.e (h.old i)).source := hy.1

theorem target {x : M} (hx : x ∈ (h.atlas.e i).target) : x ∈ (a.e (h.old i)).target := hx.1

theorem compatible : a.Compatible h.atlas where
  forward {l i y} hy hi := (a.transition l (h.old i) y hy hi.1).differentiableAt (by simp)
  backward {i l y} hy hl := (a.transition (h.old i) l y hy.1 hl).differentiableAt (by simp)

def restriction : h.atlas.Form where
  coeff i := G.coeff (h.old i)
  cont i := (G.cont (h.old i)).mono fun _ hy => h.mem hy
  herm i y hy := G.herm (h.old i) y (h.mem hy)
  change {i j y} hi hj := G.change (i := h.old i) (j := h.old j) (y := y) hi.1 hj.1

/-- The gauge is derived from the change law of the original form. -/
def potential : h.atlas.Potential :=
  h.restriction.potentialOfGram (fun i y hy => h.positive _ y (h.mem hy))
    (fun i => h.localPotential i.val)
    (fun i => ((h.data i.val).2.2.2.1.of_le (by simp)).mono (fun _ hy => hy.2))
    (fun i _ hy => (h.data i.val).2.2.2.2 hy.2)

theorem smooth : h.potential.Smooth :=
  fun i => (h.data i.val).2.2.2.1.mono (fun _ hy => hy.2)

theorem metric (hy : y ∈ (h.atlas.e i).source) :
    h.potential.metric i y = G.coeff (h.old i) y := (h.data i.val).2.2.2.2 hy.2

/-- Recover the prescribed metric even on original charts that were
omitted from the finite subcover. -/
theorem recover {l : κ} (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (h.atlas.e i).target) :
    G.coeff l y = jac (a.tr l (h.old i)) y *
      h.potential.metric i (a.tr l (h.old i) y) * (jac (a.tr l (h.old i)) y)ᴴ := by
  have src : a.tr l (h.old i) y ∈ (h.atlas.e i).source := (h.atlas.e i).map_target hi
  rw [h.metric src]
  exact G.change hy (h.target hi)

variable {φ : M → ℝ}

/-- Choose the background charts once. Every C⁴ positive perturbation
on the original cover is represented by that same atlas. -/
theorem represented (reg : ∀ l, ContDiffOn ℝ 4 (φ ∘ a.e l) (a.e l).source)
    (pos : ∀ l z, z ∈ (a.e l).source → (G.coeff l z + a.hessian φ l z).PosDef) :
    ∃ u : h.atlas.Potential, h.potential.Represents u φ := by
  apply h.potential.admissible_iff.mpr
  refine ⟨fun i => (reg (h.old i)).mono (fun _ hy => h.mem hy), fun i z hz => ?_⟩
  rw [h.metric hz]
  exact pos (h.old i) z (h.mem hz)

theorem represented_metric {u : h.atlas.Potential} (rep : h.potential.Represents u φ)
    (hy : y ∈ (h.atlas.e i).source) :
    u.metric i y = G.coeff (h.old i) y + a.hessian φ (h.old i) y := by
  rw [← h.metric hy, show a.hessian φ (h.old i) y = h.atlas.hessian φ i y from rfl,
    hessian, rep.gram hy, add_sub_cancel]

/-- In an arbitrary original chart the very same change of frame
recovers the perturbed metric, including its Hessian term. -/
theorem recover_perturbed {u : h.atlas.Potential} (rep : h.potential.Represents u φ)
    {l : κ} (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (h.atlas.e i).target) :
    G.coeff l y + a.hessian φ l y = jac (a.tr l (h.old i)) y *
      u.metric i (a.tr l (h.old i) y) * (jac (a.tr l (h.old i)) y)ᴴ := by
  have src : a.tr l (h.old i) y ∈ (h.atlas.e i).source := (h.atlas.e i).map_target hi
  have d : ContDiffAt ℝ 2 (φ ∘ a.e (h.old i)) (a.tr l (h.old i) y) :=
    ((rep.smooth i).contDiffAt ((h.atlas.e i).open_source.mem_nhds src)).of_le (by norm_num)
  rw [h.represented_metric rep src, Matrix.mul_add, Matrix.add_mul, G.change hy (h.target hi)]
  exact congrArg (_ + ·) (Potential.hessian_transition_at hy (h.target hi) d)

theorem positive_of_represented {u : h.atlas.Potential} (rep : h.potential.Represents u φ)
    {l : κ} (hy : y ∈ (a.e l).source) : (G.coeff l y + a.hessian φ l y).PosDef := by
  obtain ⟨i,hi⟩ := h.atlas.covers (a.e l y)
  rw [h.recover_perturbed rep hy hi]
  exact PosDef.mul_mul_conjTranspose_same (u.positive i _ ((h.atlas.e i).map_target hi))
    (vecMul_injective_of_isUnit
      ((jac _ _).isUnit_iff_isUnit_det.mpr (a.tr_unit hy (h.target hi))))

theorem represented_iff (reg : ∀ l, ContDiffOn ℝ 4 (φ ∘ a.e l) (a.e l).source) :
    (∃ u : h.atlas.Potential, h.potential.Represents u φ) ↔
      ∀ l z, z ∈ (a.e l).source → (G.coeff l z + a.hessian φ l z).PosDef :=
  ⟨fun ⟨_,rep⟩ _ _ hy => h.positive_of_represented rep hy,h.represented reg⟩

end Kahler.ComplexCover.Form.LocallyKahler
