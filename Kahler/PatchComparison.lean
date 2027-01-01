module

public import Kahler.HessianSeminorm
public import Kahler.NormalBochner
public import Kahler.CofactorChange
import Kahler.CompactForms
import Mathlib.Tactic.Ring

/-! # Coordinate derivative bounds in a moving normal frame

At the chosen point g₀ is the moving identity metric and g is the
reference metric with diagonal entries aᵢ. The complex matrix B sends
covectors in a fixed patch to components in the moving normal frame.
In particular, for the fixed reference matrix G the transformation
is diag(aᵢ) = B G Bᴴ. The row bounds retain aᵢ and hence sum to the
trace of the reference metric in the moving one.

The constants use only the complex dimension, a bound L on the fixed
coordinate directions and a comparison I ≤ M² G in the fixed patch.
There is no derivative of B and no uniform size assumption on B itself.
-/

@[expose] public section
noncomputable section
namespace Kahler.CompactPatch
open Matrix ComplexHessian ScalarHessian MatrixCalculus
open scoped ComplexOrder Manifold ContDiff

/-- One factor √n |L M| for each covector slot. -/
def comparisonCost (n : ℕ) (L M : ℝ) := Real.sqrt (n * L^2 * M^2)

theorem comparisonCost_nonneg (n : ℕ) (L M : ℝ) : 0 ≤ comparisonCost n L M :=
  Real.sqrt_nonneg _

theorem comparisonCost_sq (n : ℕ) (L M : ℝ) :
    comparisonCost n L M ^ 2 = n * L^2 * M^2 :=
  Real.sq_sqrt (by positivity)

variable {ι κ V : Type*} [Fintype ι] {B : Matrix ι ι ℂ} {L M r : ℝ}

/-- A compact set of positive definite reference matrices admits a
common lower bound, obtained by comparing the identity form to G. -/
theorem uniform_lower [DecidableEq ι] {K : Set (Matrix ι ι ℂ)} (hc : IsCompact K)
    (hp : ∀ G ∈ K, G.PosDef) :
    ∃ M : ℝ, 0 < M ∧ ∀ G ∈ K, (((M^2 : ℝ) : ℂ) • G - 1).PosSemidef := by
  obtain ⟨R, _, hR⟩ := compact_form_bounds hc continuousOn_id
    (continuousOn_const (c := (1 : Matrix ι ι ℂ))) hp (fun _ _ => isHermitian_one)
  have h : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨Real.sqrt (max R 1), Real.sqrt_pos.mpr h, fun G hG => ?_⟩
  rw [Real.sq_sqrt h.le]
  exact (hR _ (le_max_left _ _) G hG).2

/-- The charts used for Green's formula specify the opposite direction.
A left inverse suffices to recover either the reference or the test Hessian. -/
theorem reverse_congruence [DecidableEq ι] {T G G' : Matrix ι ι ℂ}
    (left : B * T = 1) (h : G' = T * G * Tᴴ) : G = B * G' * Bᴴ := by
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, left, one_mul, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, left, Matrix.conjTranspose_one, mul_one]

/-- A lower bound for the fixed reference metric gives the required
row bound. The transformation is by congruence towards the diagonal
frame. Neither invertibility of B nor any regularity in x is used. -/
theorem row_sq_of_reference [DecidableEq ι] {G : Matrix ι ι ℂ} {a : ι → ℝ}
    (lower : (((M^2 : ℝ) : ℂ) • G - 1).PosSemidef)
    (change : weights a = B * G * Bᴴ) (i : ι) :
    ∑ j, ‖B i j‖^2 ≤ M^2 * a i := by
  have h := (Complex.nonneg_iff.mp
    ((lower.mul_mul_conjTranspose_same B).diag_nonneg (i := i))).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← change, mul_one, Matrix.sub_apply, weights, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h
  simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] using sub_nonneg.mp h

private theorem row_sum_sq (i : ι) :
    (∑ j, ‖B i j‖)^2 ≤ (Fintype.card ι : ℝ) * ∑ j, ‖B i j‖^2 := by
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun j => ‖B i j‖)

/-- Transport a uniform entry bound on a covector to one selected row. -/
theorem component_sq {v : ι → ℂ} {D : ℝ} (h : ∀ j, ‖v j‖ ≤ D) (i : ι) :
    ‖(B *ᵥ v) i‖^2 ≤ (Fintype.card ι : ℝ) * (∑ j, ‖B i j‖^2) * D^2 := by
  have he : ‖(B *ᵥ v) i‖ ≤ (∑ j, ‖B i j‖) * D := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_mul (B i j) (v j)).le.trans (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (row_sum_sq i) (sq_nonneg _)

/-- Only a diagonal entry in the target is needed. Every entry of the
source Hessian contributes, including the off-diagonal ones. -/
theorem diagonal_norm {H : Matrix ι ι ℂ} {D : ℝ} (h : ∀ j k, ‖H j k‖ ≤ D) (i : ι) :
    ‖(B * H * Bᴴ) i i‖ ≤ (Fintype.card ι : ℝ) * (∑ j, ‖B i j‖^2) * D := by
  have hc : 0 ≤ D := (norm_nonneg _).trans (h i i)
  have e (j : ι) : ‖(B * H) i j‖ ≤ (∑ k, ‖B i k‖) * D := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_mul (B i k) (H k j)).le.trans (mul_le_mul_of_nonneg_left (h k j) (norm_nonneg _)))
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ j, ‖(B * H) i j * Bᴴ j i‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((∑ k, ‖B i k‖) * D) * ‖B i j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, conjTranspose_apply, norm_star]
      exact mul_le_mul_of_nonneg_right (e j) (norm_nonneg _)
    _ = (∑ j, ‖B i j‖)^2 * D := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_sum_sq i) hc

theorem diagonal_re {H : Matrix ι ι ℂ} {D : ℝ} (h : ∀ j k, ‖H j k‖ ≤ D) (i : ι) :
    |((B * H * Bᴴ) i i).re| ≤ (Fintype.card ι : ℝ) * (∑ j, ‖B i j‖^2) * D :=
  (Complex.abs_re_le_norm _).trans (diagonal_norm h i)

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq ι]
  [TopologicalSpace H] [MetricSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
  {A : κ → CompactPatch I X} {s : NormalPair ι V} {x : X}

/-- Uniform lower bound over a finite collection of compact pieces. -/
theorem uniform_pieces {Y : Type*} [TopologicalSpace Y] [Finite κ] (K : κ → Set Y)
    (compact : ∀ i, IsCompact (K i)) (G : κ → Y → Matrix ι ι ℂ)
    (hc : ∀ k, ContinuousOn (G k) (K k))
    (hp : ∀ k, ∀ y ∈ K k, (G k y).PosDef) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ∀ y ∈ K k, (((M^2 : ℝ) : ℂ) • G k y - 1).PosSemidef := by
  have hk : IsCompact (⋃ k, G k '' K k) :=
    isCompact_iUnion (fun k => (compact k).image_of_continuousOn (hc k))
  obtain ⟨D, hD, hd⟩ := uniform_lower hk (by
    intro g hg
    obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.mp hg
    exact hp k y hy)
  exact ⟨D, hD, fun k y hy => hd _ (Set.mem_iUnion.mpr ⟨k, y, hy, rfl⟩)⟩

/-- Choose M once for all compact coordinate pieces, before selecting
a moving metric, normal frame, point, test function or scale. -/
theorem uniform_reference [Finite κ] (A : κ → CompactPatch I X) (G : κ → E → Matrix ι ι ℂ)
    (hc : ∀ k, ContinuousOn (G k) (A k).carrier)
    (hp : ∀ k, ∀ y ∈ (A k).carrier, (G k y).PosDef) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ∀ y ∈ (A k).carrier, (((M^2 : ℝ) : ℂ) • G k y - 1).PosSemidef :=
  uniform_pieces (fun i => (A i).carrier) (fun i => (A i).compact) G hc hp

/-- Geometry shared by all test functions. The comparison takes place
only at x. No extension of this frame across the patch is required. -/
structure Comparison (A : κ → CompactPatch I X) (s : NormalPair ι V) (x : X) (L M : ℝ) where
  chart : κ
  y : E
  mem : y ∈ (A chart).carrier
  point : (A chart).param y = x
  U : ι → E
  V' : ι → E
  left : ∀ j, ‖U j‖ ≤ L
  right : ∀ j, ‖V' j‖ ≤ L
  B : Matrix ι ι ℂ
  rows : ∀ i, ∑ j, ‖B i j‖^2 ≤ M^2 * s.a i

/-- A covector and a mixed Hessian transformed by a common matrix.
The two component bounds may be obtained from any coordinate seminorm. -/
theorem transformed_bounds {a : V → ℂ} {v : ι → ℂ} {H : Matrix ι ι ℂ} {N : ℝ}
    (rows : ∀ i, ∑ j, ‖B i j‖^2 ≤ M^2 * s.a i)
    (de : grad s.X s.Y a s.x = B *ᵥ v)
    (he : gram s.X s.Y a s.x = B * H * Bᴴ)
    (dv : ∀ j, ‖v j‖ ≤ N * L) (dh : ∀ j k, ‖H j k‖ ≤ N * L * L) :
    let D := comparisonCost (Fintype.card ι) L M
    (s.normSq a s.x).re ≤ (D * N)^2 * Wedge.trace s.a ∧
    |s.normalLap a| ≤ D^2 * N * Wedge.trace s.a := by
  intro D
  have hD : D^2 = (Fintype.card ι : ℝ) * L^2 * M^2 := comparisonCost_sq _ _ _
  have row (i : ι) : (Fintype.card ι : ℝ) * (∑ j, ‖B i j‖^2) ≤
      Fintype.card ι * (M^2 * s.a i) :=
    mul_le_mul_of_nonneg_left (rows i) (Nat.cast_nonneg _)
  constructor
  · rw [s.normSq_re, Wedge.trace, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖grad s.X s.Y a s.x i‖^2 ≤ _
    rw [de]
    refine (component_sq dv i).trans ((mul_le_mul_of_nonneg_right (row i)
      (sq_nonneg _)).trans_eq ?_)
    rw [mul_pow D, hD]
    ring
  · rw [s.normalLap_eq, he, Matrix.trace, Complex.re_sum, Wedge.trace, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hc : 0 ≤ N * L * L := (norm_nonneg _).trans (dh i i)
    refine (diagonal_re dh i).trans ((mul_le_mul_of_nonneg_right (row i) hc).trans_eq ?_)
    rw [hD]
    ring

/-- Convert the two seminorm budgets to the scaled estimates. -/
theorem scaled_bounds {a : V → ℂ} {D N : ℝ} (hc : 0 ≤ D) (hn : 0 ≤ N)
    (h : (s.normSq a s.x).re ≤ (D * N)^2 * Wedge.trace s.a ∧
      |s.normalLap a| ≤ D^2 * N * Wedge.trace s.a) (h₁ : N < 1/r) (h₂ : N < 1/r^2) :
    (s.normSq a s.x).re ≤ (D/r)^2 * (1 + Wedge.trace s.a) ∧
    |s.normalLap a| ≤ D^2/r^2 * (1 + Wedge.trace s.a) := by
  have hT := s.referenceTrace_nonneg
  obtain ⟨hg, hh⟩ := h
  constructor
  · refine hg.trans (mul_le_mul ?_ (le_add_of_nonneg_left zero_le_one) hT (sq_nonneg _))
    exact pow_le_pow_left₀ (mul_nonneg hc hn)
      ((mul_le_mul_of_nonneg_left h₁.le hc).trans_eq (by ring)) 2
  · refine hh.trans (mul_le_mul ?_ (le_add_of_nonneg_left zero_le_one) hT (by positivity))
    exact (mul_le_mul_of_nonneg_left h₂.le (sq_nonneg D)).trans_eq (by ring)

namespace Comparison

variable (c : Comparison A s x L M)

def pull (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (z : E) : ℂ := f ((A c.chart).param z)

/-- The holomorphic change of coordinates for a scalar represented by
a in the moving normal chart and by pull f in the fixed chart. -/
structure Transforms (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (a : V → ℂ) : Prop where
  gradient : grad s.X s.Y a s.x = c.B *ᵥ grad c.U c.V' (c.pull f) c.y
  hessian : gram s.X s.Y a s.x = c.B * gram c.U c.V' (c.pull f) c.y * c.Bᴴ

variable {f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯} {a : V → ℂ}

/-- Reuse a change already supplied for the Green identities. -/
theorem of_testChange {T : Matrix ι ι ℂ} (left : c.B * T = 1)
    (h : RealFlux.TestChange T s.X s.Y a a s.x c.U c.V' (c.pull f) (c.pull f) c.y) :
    c.Transforms f a := by
  refine ⟨?_, reverse_congruence left h.hessian⟩
  rw [h.du, Matrix.mulVec_mulVec, left, Matrix.one_mulVec]

variable [Fintype κ]

/-- Raw estimates before fixing a smoothing radius. -/
theorem raw_bounds (t : c.Transforms f a) :
    let D := comparisonCost (Fintype.card ι) L M
    (s.normSq a s.x).re ≤ (D * seminorm A f)^2 * Wedge.trace s.a ∧
    |s.normalLap a| ≤ D^2 * seminorm A f * Wedge.trace s.a := by
  exact transformed_bounds c.rows t.gradient t.hessian
    (fun j => dz_le A f c.chart c.mem (c.left j) (c.right j))
    (metric_le A f c.chart c.mem c.left c.right)

/-- The same constants work for every smoothing scale and every slice
with the fixed coordinate and reference bounds L and M. -/
theorem bounds (t : c.Transforms f a) (h₁ : seminorm A f < 1/r) (h₂ : seminorm A f < 1/r^2) :
    let D := comparisonCost (Fintype.card ι) L M
    (s.normSq a s.x).re ≤ (D/r)^2 * (1 + Wedge.trace s.a) ∧
    |s.normalLap a| ≤ D^2/r^2 * (1 + Wedge.trace s.a) := by
  exact scaled_bounds (comparisonCost_nonneg _ _ _) (apply_nonneg _ _) (c.raw_bounds t) h₁ h₂

end Comparison
end Kahler.CompactPatch
