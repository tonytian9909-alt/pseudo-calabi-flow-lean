module

public import Kahler.LinearizedTest
public import Kahler.SmoothPotential
import Kahler.GramLinear
import Mathlib.Tactic.NormNum

/-! # Positive Hermitian forms with local Kähler potentials

The primitive is local even inside a single chart. Its existence gives
regularity of the coefficient matrix. When the primitives are defined
on whole chart domains, the change of frame law forces their differences
on the overlaps to be pluriharmonic.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder ContDiff Topology Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

/-- The choice of neighbourhood and potential may depend on the point. -/
def LocalGram (a : ComplexCover ι κ M) (T : κ → W → Matrix ι ι ℂ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → ∃ (U : Set W) (f : W → ℝ),
    IsOpen U ∧ y ∈ U ∧ U ⊆ (a.e i).source ∧ ContDiffOn ℝ ∞ f U ∧
      EqOn (gram X Y (complexify f)) (T i) U

namespace Form

structure LocallyKahler (G : a.Form) : Prop where
  positive : ∀ i y, y ∈ (a.e i).source → (G.coeff i y).PosDef
  primitive : a.LocalGram G.coeff

theorem locallyKahler_metric {b : a.Potential} (hb : b.Smooth) :
    (metric b).LocallyKahler where
  positive := b.positive
  primitive i _ hy := ⟨_,b.v i,(a.e i).open_source,hy,Subset.rfl,hb i,fun _ _ => rfl⟩

/-- Assemble an actual potential from primitives on chart domains.
Only four derivatives are used here. -/
def potentialOfGram (G : a.Form)
    (pos : ∀ i y, y ∈ (a.e i).source → (G.coeff i y).PosDef)
    (v : κ → W → ℝ) (reg : ∀ i, ContDiffOn ℝ 4 (v i) (a.e i).source)
    (eq : ∀ i, EqOn (gram X Y (complexify (v i))) (G.coeff i) (a.e i).source) :
    a.Potential where
  v := v
  smooth := reg
  positive i y hy := by
    rw [eq i hy]
    exact pos i y hy
  gauge i j y hi hj := by
    have d (l : κ) (z : W) (hz : z ∈ (a.e l).source) :
        ContDiffAt ℝ 2 (complexify (v l)) z :=
      ((smooth_complexify (reg l)).contDiffAt ((a.e l).open_source.mem_nhds hz)).of_le
        (by norm_num)
    have ht : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
    have dj := d j _ (a.tr_mem hj)
    rw [gram_sub X Y (d i _ hi) (dj.comp y (ht.restrict_scalars ℝ)),
      gram_pullback ht dj, eq i hi, eq j (a.tr_mem hj), G.change hi hj, sub_self]

end Form

namespace LocalGram
variable {T : κ → (ι → ℂ) → Matrix ι ι ℂ} (h : a.LocalGram T)
  (pos : ∀ i y, y ∈ (a.e i).source → (T i y).PosDef)
  (change : ∀ {i j y}, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    T i y = jac (a.tr i j) y * T j (a.tr i j y) * (jac (a.tr i j) y)ᴴ)

include h in
theorem smooth (i : κ) : ContDiffOn ℝ ∞ (T i) (a.e i).source := by
  intro y hy
  obtain ⟨U,f,op,mem,_,reg,eq⟩ := h i y hy
  have d := (smooth_complexify reg).contDiffAt (op.mem_nhds mem)
  exact ((contDiff_gram X Y d (m := ∞) (by simp)).congr_of_eventuallyEq
    ((op.eventually_mem mem).mono fun _ z => (eq z).symm)).contDiffWithinAt

/-- Continuity and Hermitian symmetry need no extra hypotheses on the
input coefficient matrices. -/
def form : a.Form where
  coeff := T
  cont i := (h.smooth i).continuousOn
  herm i y hy := (pos i y hy).isHermitian
  change := change

theorem locallyKahler : (h.form pos change).LocallyKahler := ⟨pos,h⟩

end LocalGram
end Kahler.ComplexCover
