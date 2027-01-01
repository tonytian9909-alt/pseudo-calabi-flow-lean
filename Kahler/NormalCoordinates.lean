module

public import Kahler.ThirdPullback
public import Kahler.QuadraticChange
public import Kahler.SimultaneousFrame
public import Kahler.LocalBiholomorphism
public import Kahler.NormalPair

/-! # Normal coordinates for two positive Kähler potentials

Start with arbitrary real C⁴ potentials in a single complex chart.
An affine normalization puts the first form at the identity and the
second in diagonal form. A holomorphic quadratic change, tangent to the
identity, cancels the first derivatives of the first metric. The resulting
coordinates have an actual local holomorphic inverse at their centre.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix MatrixCalculus ComplexHessian ComplexCoordinates QuadraticChange
open scoped ComplexOrder ComplexConjugate Topology ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {b u : (ι → ℂ) → ℂ} {p : ι → ℂ}

namespace QuadraticChange

theorem gram_zero (C : ι → ι → ι → ℂ) (hb : ContDiffAt ℝ 2 b 0) :
    gram X Y (b ∘ change C) 0 = gram X Y b 0 := by
  have h : ContDiffAt ℂ 2 (change C) 0 := ((smooth C).of_le (by simp)).contDiffAt
  rw [gram_pullback h (by rw [change_zero]; exact hb), change_zero, jac_zero,
    conjTranspose_one, one_mul, mul_one]

/-- The second derivative is symmetric in the two holomorphic indices,
by commutation of third derivatives of the potential. -/
theorem normal (hb : ContDiffAt ℝ 3 b 0) (hg : gram X Y b 0 = 1) (k i j : ι) :
    third X Y (b ∘ change (third X Y b 0)) 0 k i j = 0 := by
  let C := third X Y b 0
  have h : ContDiffAt ℂ 3 (change C) 0 := ((smooth C).of_le (by simp)).contDiffAt
  have hs : ∀ k i j, C k i j = C i k j := ComplexHessian.symm X Y hb
  rw [third_tangent h (jac_zero C) (by rw [change_zero]; exact hb)
    (by rw [change_zero]; exact hg), dz_jac hs, change_zero]
  exact neg_add_cancel _

end QuadraticChange

/-- Both potentials are expressed in the original coordinates.
The new coordinates have centre zero and map into the original chart. -/
structure NormalCoordinates (b u : (ι → ℂ) → ℂ) (p : ι → ℂ) where
  map : (ι → ℂ) → ι → ℂ
  center : map 0 = p
  coord : LocalBiholomorphism map 0
  a : ι → ℝ
  pos : ∀ i, 0 < a i
  base : gram X Y (b ∘ map) 0 = 1
  normal : ∀ k i j, third X Y (b ∘ map) 0 k i j = 0
  diag : gram X Y (u ∘ map) 0 = weights a

namespace NormalCoordinates

omit [DecidableEq ι] in
theorem affine_diff (A : Matrix ι ι ℂ) (hb : ContDiffAt ℝ 4 b p) :
    ContDiffAt ℝ 4 (b ∘ affine p A) 0 :=
  (show ContDiffAt ℝ 4 b (affine p A 0) from by rw [affine_zero]; exact hb).comp 0
    ((affine_smooth p A).restrict_scalars ℝ).contDiffAt

/-- A prescribed linear part can be used, including when the second
metric has repeated eigenvalues. -/
def of_frame (hb : ContDiffAt ℝ 4 b p) (hu : ContDiffAt ℝ 4 u p)
    {A : Matrix ι ι ℂ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h₀ : A * gram X Y b p * Aᴴ = 1) (h₁ : A * gram X Y u p * Aᴴ = weights a) :
    NormalCoordinates b u p := by
  let C := third X Y (b ∘ affine p A) 0
  have db := affine_diff A hb
  have du := affine_diff A hu
  have e₀ := (gram_affine p A (hb.of_le (by norm_num))).trans h₀
  have e₁ := (gram_affine p A (hu.of_le (by norm_num))).trans h₁
  have dq : ContDiffAt ℂ 4 (change C) 0 := ((smooth C).of_le (by simp)).contDiffAt
  have dl : ContDiffAt ℂ 4 (affine p A) (change C 0) := (affine_smooth _ _).contDiffAt
  refine ⟨affine p A ∘ change C, ?_, localBiholomorphism (dl.comp 0 dq) ?_, a, ha, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, change_zero, affine_zero]
  · rw [jac_comp (dl.differentiableAt (by norm_num)) (dq.differentiableAt (by norm_num)),
      affine_jac, jac_zero, Matrix.one_mul]
    exact unit_of_normalized h₀
  · rw [← Function.comp_assoc b]
    exact (gram_zero C (db.of_le (by norm_num))).trans e₀
  · intro k i j
    rw [← Function.comp_assoc b]
    exact QuadraticChange.normal (db.of_le (by norm_num)) e₀ k i j
  · rw [← Function.comp_assoc u]
    exact (gram_zero C (du.of_le (by norm_num))).trans e₁

/-- Only the two metric matrices enter the choice of linear frame.
The quadratic correction is then determined by the reference potential. -/
def of_posDef (hb : ContDiffAt ℝ 4 b p) (hu : ContDiffAt ℝ 4 u p)
    (h₀ : (gram X Y b p).PosDef) (h₁ : (gram X Y u p).PosDef) :
    NormalCoordinates b u p :=
  let h := (simultaneous_frame h₀ h₁).choose_spec.choose_spec
  of_frame hb hu h.2.1 h.2.2.1 h.2.2.2

private theorem chosen_frame_congr {G H G' H' : Matrix ι ι ℂ}
    (hg : G.PosDef) (hh : H.PosDef) (hg' : G'.PosDef) (hh' : H'.PosDef)
    (eg : G' = G) (eh : H' = H) :
    (simultaneous_frame hg' hh').choose = (simultaneous_frame hg hh).choose := by
  subst G' H'
  rfl

private theorem map_of_posDef (hb : ContDiffAt ℝ 4 b p) (hu : ContDiffAt ℝ 4 u p)
    (h₀ : (gram X Y b p).PosDef) (h₁ : (gram X Y u p).PosDef) :
    (of_posDef hb hu h₀ h₁).map =
      let A := (simultaneous_frame h₀ h₁).choose
      affine p A ∘ change (third X Y (b ∘ affine p A) 0) := rfl

/-- Changing either additive normalization preserves the actual coordinate
map, including the choice of frame in repeated eigenspaces. -/
theorem map_congr_const {b' u' : (ι → ℂ) → ℂ}
    (hb : ContDiffAt ℝ 4 b p) (hu : ContDiffAt ℝ 4 u p)
    (h₀ : (gram X Y b p).PosDef) (h₁ : (gram X Y u p).PosDef)
    (hb' : ContDiffAt ℝ 4 b' p) (hu' : ContDiffAt ℝ 4 u' p)
    (h₀' : (gram X Y b' p).PosDef) (h₁' : (gram X Y u' p).PosDef)
    {c d : ℂ} (eb : b' = fun z => b z + c) (eu : u' = fun z => u z + d) :
    (of_posDef hb' hu' h₀' h₁').map = (of_posDef hb hu h₀ h₁).map := by
  have e := chosen_frame_congr h₀ h₁ h₀' h₁' (by rw [eb, gram_add_const])
    (by rw [eu, gram_add_const])
  rw [map_of_posDef, map_of_posDef, e]
  have ht (A : Matrix ι ι ℂ) :
      third X Y (b' ∘ affine p A) 0 = third X Y (b ∘ affine p A) 0 := by
    funext k i j
    simp only [eb, Function.comp_def, third, metric_add_const]
  simp only [ht]

variable (c : NormalCoordinates b u p)

theorem smooth_pull {v : (ι → ℂ) → ℂ} (h : ContDiffAt ℝ 4 v p) :
    ContDiffAt ℝ 4 (v ∘ c.map) 0 :=
  (show ContDiffAt ℝ 4 v (c.map 0) from by rw [c.center]; exact h).comp 0
    (c.coord.smooth_at.restrict_scalars ℝ)

/-- The exact interface used by the spatial and evolution estimates. -/
def pair (hb : ContDiffAt ℝ 4 b p) (hu : ContDiffAt ℝ 4 u p)
    (rb : ∀ y, conj (b y) = b y) (ru : ∀ y, conj (u y) = u y) :
    NormalPair ι (ι → ℂ) where
  X := X
  Y := Y
  x := 0
  b := b ∘ c.map
  u := u ∘ c.map
  baseReal _ := rb _
  real _ := ru _
  baseSmooth := c.smooth_pull hb
  smooth := c.smooth_pull hu
  a := c.a
  pos := c.pos
  base := c.base
  normal := c.normal
  diag := c.diag

end NormalCoordinates
end Kahler
