module

public import Kahler.VolumePencil
public import Kahler.IntegralPolynomial
import Kahler.DetPencil
import Kahler.Density
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Polynomiality of tested sums of positive forms

Integrate against one fixed volume. Integrability of every coefficient
follows from integrability at fixed positive sample points.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Polynomial MeasureTheory Set
open scoped Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Countable κ] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b u v : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {f : M → ℝ}

local notation "n" => Fintype.card ι

theorem pencil_parameter {t : ℝ} (ht : 0 ≤ t) :
    t / (1+t) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht (by positivity), (div_le_iff₀ (by positivity : 0 < 1+t)).mpr
    (by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)⟩

omit [Countable κ] [MeasurableSpace M] [BorelSpace M] in
theorem pencil_metric {t : ℝ} (ht : 0 ≤ t) {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    (1+t) • (b.segment u (t/(1+t))).metric i y = b.metric i y + t • u.metric i y := by
  rw [b.segment_metric u (pencil_parameter ht) hy, smul_add, smul_smul,
    mul_div_cancel₀ _ (by positivity : 1+t ≠ 0)]
  module

variable [CompactSpace M]

include b in
private theorem integral_pencil (hf : Continuous f)
    (D : Set ℝ) (sub : Ioo 0 1 ⊆ D) (c : ℝ → ℝ) (k : ℝ → a.Potential)
    (affine : ∀ i y, y ∈ (a.e i).source → ∃ A B : Matrix ι ι ℂ,
      ∀ t ∈ D, c t • (k t).metric i y = A + t • B) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t ∈ D,
      p.eval t = c t ^ n * ∫ x, f x ∂(k t).volume ν := by
  let F (t : ℝ) (x : M) := c t ^ n * (Real.exp (b.ratio (k t) x) * f x)
  have localPoly (x : M) : ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t ∈ D, p.eval t = F t x := by
    obtain ⟨A,B,e⟩ := affine _ _ (a.point_mem x)
    obtain ⟨p,hp,ev⟩ := MatrixCalculus.det_pencil_poly A B
    let d := (b.metric (a.index x) (a.point x)).det.re
    refine ⟨C (f x / d) * p,(natDegree_C_mul_le _ _).trans hp,fun t ht => ?_⟩
    have ratio := b.exp_ratio (k t) (a.point_mem x)
    rw [a.point_eq] at ratio
    rw [eval_mul, eval_C, ← ev, ← e t ht, Matrix.det_smul_of_tower]
    dsimp only [F,d]
    rw [ratio, Complex.smul_re, smul_eq_mul]
    ring
  choose p deg ev using localPoly
  let := b.volume_finite ν
  have int (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      Integrable (fun x => (p x).eval t) (b.volume ν) := by
    simp_rw [fun x => ev x t (sub ht)]
    exact (continuous_const.mul ((b.continuous_ratio (k t)).rexp.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨q,hq,eq,_⟩ := exists_polynomial_integral deg int
  refine ⟨q,hq,fun t ht => ?_⟩
  rw [eq, b.volume_ratio ν (k t), integral_exp_density (b.continuous_ratio _), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => ev x t ht)

/-- The positive ray determines all coefficients, including the endpoints. -/
theorem volumePencil_polynomial (hf : Continuous f) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, 0 ≤ t → p.eval t = b.volumePencil u ν f t :=
  b.integral_pencil ν hf (Ici 0) (fun _ ht => ht.1.le) (fun t => 1+t)
    (fun t => b.segment u (t/(1+t)))
    (fun i y hy => ⟨b.metric i y,u.metric i y,fun _ ht => b.pencil_metric u ht hy⟩)

/-- Moving only the background of a pencil also gives degree at most n. -/
theorem volumePencil_segment_polynomial (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s ∈ Icc (0:ℝ) 1,
      p.eval s = (b.segment v s).volumePencil u ν f t := by
  refine b.integral_pencil ν hf (Icc 0 1) Ioo_subset_Icc_self (fun _ => 1+t)
    (fun s => (b.segment v s).segment u (t/(1+t))) ?_
  intro i y hy
  refine ⟨b.metric i y + t • u.metric i y,v.metric i y - b.metric i y,fun s hs => ?_⟩
  rw [(b.segment v s).pencil_metric u ht hy,b.segment_metric v hs hy,add_right_comm]

end Kahler.ComplexCover.Potential
