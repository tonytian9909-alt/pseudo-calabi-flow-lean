module

public import Kahler.CompactCover
public import Kahler.CompactForms
public import Kahler.CoverMass
public import Kahler.LinearizedTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # Affine variations of a Kähler potential on a compact cover

Positivity holds in a two-sided neighbourhood of the origin for each
C² direction. For C⁴ directions the whole variation lies in the class
of potentials used by the cover integration lemmas.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter Set
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] {G D : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem MatrixCalculus.affine_positive {s C : ℝ} (hg : G.PosDef)
    (h : (D + (C : ℂ) • G).PosSemidef ∧ ((C : ℂ) • G - D).PosSemidef)
    (hs : |s| * C < 1) : (G + s • D).PosDef := by
  have e : (C : ℂ) • G = C • G := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [e] at h
  have h' := hg.smul (sub_pos.mpr hs)
  rcases le_total 0 s with hp | hp
  · have k := h'.add_posSemidef (h.1.smul hp)
    rw [abs_of_nonneg hp] at k
    convert k using 1
    module
  · have k := h'.add_posSemidef (h.2.smul (neg_nonneg.mpr hp))
    rw [abs_of_nonpos hp] at k
    convert k using 1
    module

namespace ComplexCover
variable [DecidableEq ι] {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {f : M → ℝ} {i j : κ} {y : ι → ℂ}

def hessian (a : ComplexCover ι κ M) (f : M → ℝ) (i : κ) :=
  gram X Y (complexify (f ∘ a.e i))

theorem hessian_hermitian (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source)
    (hy : y ∈ (a.e i).source) : (a.hessian f i y).IsHermitian := by
  ext k l : 1
  exact conj_metric X Y ((smooth_complexify (hf i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)) (fun _ => Complex.conj_ofReal _) l k

structure Form (a : ComplexCover ι κ M) where
  coeff : κ → (ι → ℂ) → Matrix ι ι ℂ
  cont : ∀ i, ContinuousOn (coeff i) (a.e i).source
  herm : ∀ i y, y ∈ (a.e i).source → (coeff i y).IsHermitian
  change : ∀ {i j y}, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    coeff i y = jac (a.tr i j) y * coeff j (a.tr i j y) * (jac (a.tr i j) y)ᴴ

namespace Form

def hess (f : M → ℝ) (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) : a.Form where
  coeff := a.hessian f
  cont i _ hy := (contDiff_gram X Y ((smooth_complexify (hf i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)) (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  herm _ _ := hessian_hermitian hf
  change := Potential.hessian_transition hf

/-- A C⁴ local primitive in every chart. The transition law follows
from the congruence of the form. -/
def LocallyHessian (T : a.Form) : Prop :=
  ∃ v : κ → (ι → ℂ) → ℝ, (∀ i, ContDiffOn ℝ 4 (v i) (a.e i).source) ∧
    ∀ i y, y ∈ (a.e i).source → T.coeff i y = gram X Y (complexify (v i)) y

theorem hess_local (hf : ∀ i, ContDiffOn ℝ 4 (f ∘ a.e i) (a.e i).source) :
    (hess f (fun i => (hf i).of_le (by norm_num))).LocallyHessian :=
  ⟨fun i => f ∘ a.e i, hf, fun _ _ _ => rfl⟩

end Form

namespace Potential
variable (b : a.Potential)

theorem form_bounds [CompactSpace M]
    (T : a.Form) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, y ∈ (a.e i).source →
      (T.coeff i y + (C : ℂ) • b.metric i y).PosSemidef ∧
      ((C : ℂ) • b.metric i y - T.coeff i y).PosSemidef := by
  let P (D : ℝ) (x : M) := ∀ j z, z ∈ (a.e j).source → a.e j z = x →
    (T.coeff j z + (D : ℂ) • b.metric j z).PosSemidef ∧
    ((D : ℂ) • b.metric j z - T.coeff j z).PosSemidef
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≥ C, ∀ x ∈ univ, P D x by
    obtain ⟨C,hc,h⟩ := h
    exact ⟨C,hc,fun i y hy => h C le_rfl _ (mem_univ _) i y hy rfl⟩
  apply a.uniform_of_charts isCompact_univ
  intro i K hk hs
  have cg : ContinuousOn (b.metric i) K := fun _ hy =>
    (contDiff_gram X Y (b.smooth_at (hs hy)) (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have ch := (T.cont i).mono hs
  obtain ⟨C,hc,h⟩ := compact_form_bounds hk cg ch
    (fun y hy => b.positive i y (hs hy)) (fun y hy => T.herm i y (hs hy))
  refine ⟨C,hc,fun D hd y hy j z hz e => ?_⟩
  have hx : a.e j z ∈ (a.e i).target := e.symm ▸ (a.e i).map_source (hs hy)
  have ez : a.tr j i z = y := by rw [tr, Function.comp_apply, e, (a.e i).left_inv (hs hy)]
  have g := b.congruence hz hx
  have d := T.change hz hx
  rw [ez] at g d
  exact form_bounds_congruence g d (h D hd y hy)

/-- Realize b + sT by a two-sided path of positive potentials.
A single global primitive of T is unnecessary. -/
theorem form_path [CompactSpace M] {T : a.Form} (ht : T.LocallyHessian) :
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ ∃ u : ℝ → a.Potential, u 0 = b ∧
      ∀ s ∈ I, ∀ i y, y ∈ (a.e i).source →
        (u s).metric i y = b.metric i y + s • T.coeff i y := by
  obtain ⟨C, _, h⟩ := b.form_bounds T
  obtain ⟨v,hv,he⟩ := ht
  let I := {s : ℝ | |s| * C < 1}
  let p (s : ℝ) (i : κ) (z : ι → ℂ) := b.v i z + s * v i z
  have smooth (s : ℝ) (i : κ) : ContDiffOn ℝ 4 (p s i) (a.e i).source :=
    (b.smooth i).add (contDiffOn_const.mul (hv i))
  have alg (s : ℝ) (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
      gram X Y (complexify (p s i)) y = b.metric i y + s • T.coeff i y := by
    rw [he i y hy]
    simpa only [p, one_mul, one_smul] using!
      gram_real_linear X Y 1 s ((b.smooth_at hy).of_le (by norm_num))
        (((smooth_complexify (hv i)).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le
          (by norm_num))
  have gauge (s : ℝ) (i j : κ) (y : ι → ℂ) (hi : y ∈ (a.e i).source)
      (hj : a.e i y ∈ (a.e j).target) :
      gram X Y (complexify (p s i) - complexify (p s j) ∘ a.tr i j) y = 0 := by
    have d (k : κ) (z : ι → ℂ) (hz : z ∈ (a.e k).source) :
        ContDiffAt ℝ 2 (complexify (p s k)) z :=
      ((smooth_complexify (smooth s k)).contDiffAt ((a.e k).open_source.mem_nhds hz)).of_le
        (by norm_num)
    have r := d j _ (a.tr_mem hj)
    let g := hol ((a.transition i j y hi hj).of_le (by norm_num))
    have e : gram X Y (complexify (p s j) ∘ a.tr i j) y =
        jac (a.tr i j) y * gram X Y (complexify (p s j)) (a.tr i j y) * (jac (a.tr i j) y)ᴴ :=
      g.hessian r
    rw [gram_sub X Y (d _ _ hi) (r.comp y g.smooth), e,
      alg s i y hi, alg s j _ (a.tr_mem hj), b.congruence hi hj, T.change hi hj,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sub_self]
  have ex (s : ℝ) : ∃ u : a.Potential, (s = 0 → u = b) ∧ ∀ _ : s ∈ I, ∀ i y,
      y ∈ (a.e i).source → u.metric i y = b.metric i y + s • T.coeff i y := by
    by_cases hs : s ∈ I ∧ s ≠ 0
    · have pos (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
          (gram X Y (complexify (p s i)) y).PosDef := by
        rw [alg s i y hy]
        exact affine_positive (b.positive i y hy) (h i y hy) hs.1
      exact ⟨⟨p s,smooth s,pos,gauge s⟩,fun he => (hs.2 he).elim,fun _ => alg s⟩
    · refine ⟨b,fun _ => rfl,fun h₀ i y _ => ?_⟩
      have he : s = 0 := by_contra fun ne => hs ⟨h₀, ne⟩
      rw [he, zero_smul, add_zero]
  choose u hu hm using ex
  exact ⟨I, isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const,
    by simp [I], u, hu 0 rfl, hm⟩

end Potential
end ComplexCover
end Kahler
