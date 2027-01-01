module

public import Kahler.Energy.CoverAubinGreen
import Kahler.DetPencil
import Kahler.CompactParameter
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact interpolation of Dirichlet energy on an affine segment

Interpolate the determinant along the metric segment, then differentiate
in a separate matrix direction. Only this second parameter is varied
when taking the derivative. In particular no variation of the metric by
the Hessian of a nonsmooth potential is required. The spatial test needs
just two derivatives for Green's formula.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory
open scoped Topology ComplexOrder

namespace MatrixCalculus

/-- Common nodes for every affine family of matrices in the given
dimension. No positivity assumption on the direction H is used. -/
theorem det_trace_interpolation (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ (t : Fin (Fintype.card ι + 1) → ℝ) (A : Fin (Fintype.card ι + 1) → ℝ → ℝ),
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, Differentiable ℝ (A i)) ∧
      ∀ (G : ℝ → Matrix ι ι ℂ) (B D H : Matrix ι ι ℂ),
        (∀ s ∈ Icc (0 : ℝ) 1, G s = B + s • D) →
        (∀ s ∈ Icc (0 : ℝ) 1, 0 < (G s).det) →
        ∀ s ∈ Icc (0 : ℝ) 1, (G s).det.re * ((G s)⁻¹ * H).trace.re =
          ∑ i, A i s * ((G (t i)).det.re * ((G (t i))⁻¹ * H).trace.re) := by
  let F (s : ℝ) (p : Matrix ι ι ℂ × Matrix ι ι ℂ) := (p.1 + s • p.2).det.re
  have hs : Icc (0 : ℝ) 1 ∈ 𝓝 (1/2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨nodes, basis, sub, card, rep⟩ :=
    CompactParameter.interpolate (n := Fintype.card ι) (f := F) hs (fun p => by
      obtain ⟨q, hq, eq⟩ := det_pencil_poly p.1 p.2
      exact ⟨q, hq, fun r _ => eq r⟩)
  let e := (Finset.equivFinOfCardEq card).symm
  refine ⟨fun i => e i, fun i s => (basis (e i)).eval s,
    fun i => sub (e i).property, fun i => (basis (e i)).differentiable, ?_⟩
  intro G B D H affine pos s hs
  have expand (r : ℝ) : (G s + r • H).det.re =
      ∑ t ∈ nodes, (G t + r • H).det.re * (basis t).eval s := by
    rw [affine s hs, add_right_comm]
    refine (rep s hs (B + r • H, D)).trans (Finset.sum_congr rfl ?_)
    intro t ht
    rw [affine t (sub ht), add_right_comm]
  have deriv := HasDerivAt.fun_sum (u := nodes) fun t ht =>
    (det_pencil_deriv (G t) H (pos t (sub ht))).mul_const ((basis t).eval s)
  refine ((det_pencil_deriv (G s) H (pos s hs)).unique
    (deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall expand))).trans ?_
  let term (t : ℝ) := ((G t).det.re * ((G t)⁻¹ * H).trace.re) * (basis t).eval s
  refine (nodes.sum_attach term).symm.trans ?_
  refine (e.sum_comp (fun i : nodes => term i)).symm.trans (Finset.sum_congr rfl ?_)
  exact fun _ _ => mul_comm _ _

end MatrixCalculus

namespace ComplexCover.Potential
open ComplexHessian ComplexCoordinates
open PotentialChart (complexify)

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k u : a.Potential} {φ : X → ℝ}

/-- The same nodes work for every C² test and every point. -/
theorem segment_laplacian_interpolation (k u : a.Potential) :
    ∃ (t : Fin (Fintype.card ι + 1) → ℝ) (A : Fin (Fintype.card ι + 1) → ℝ → ℝ),
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, Differentiable ℝ (A i)) ∧
      ∀ v : X → ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
        Real.exp (k.ratio (k.segment u s) x) * (k.segment u s).laplacian v x =
          ∑ i, A i s * (Real.exp (k.ratio (k.segment u (t i)) x) *
            (k.segment u (t i)).laplacian v x) := by
  obtain ⟨t, A, nodes, diff, interp⟩ := MatrixCalculus.det_trace_interpolation ι
  refine ⟨t, A, nodes, diff, ?_⟩
  intro v s hs x
  let i := a.index x
  let y := a.point x
  have hy : y ∈ (a.e i).source := a.point_mem x
  let G (r : ℝ) := (k.segment u r).metric i y
  let H := gram ComplexCoordinates.X Y (complexify (v ∘ a.e i)) y
  have trace (r : ℝ) : Real.exp (k.ratio (k.segment u r) x) *
      (k.segment u r).laplacian v x =
      ((G r).det.re * ((G r)⁻¹ * H).trace.re) / (k.metric i y).det.re := by
    have density := k.exp_ratio (k.segment u r) hy
    rw [show a.e i y = x from a.point_eq x] at density
    rw [density, div_mul_eq_mul_div]
    rfl
  rw [trace, interp G (k.metric i y) (u.metric i y - k.metric i y) H
    (fun _ hr => k.segment_metric u hr hy) (fun r _ => (k.segment u r).metric_det_pos hy) s hs,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [trace, mul_div_assoc]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- Interpolation of the probability-normalized energy. Membership in
one Kähler class keeps the normalization fixed on the segment. -/
theorem Represents.dirichlet_interpolation (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hu : k.Represents u φ) :
    ∃ (t : Fin (Fintype.card ι + 1) → ℝ) (A : Fin (Fintype.card ι + 1) → ℝ → ℝ),
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, Differentiable ℝ (A i)) ∧
      ∀ v, a.Twice v → ∀ s ∈ Icc (0 : ℝ) 1,
        (k.segment u s).dirichlet ν v =
          ∑ i, A i s * (k.segment u (t i)).dirichlet ν v := by
  obtain ⟨t, A, nodes, diff, interp⟩ := k.segment_laplacian_interpolation u
  refine ⟨t, A, nodes, diff, ?_⟩
  intro v hv s hs
  let J (r : ℝ) (x : X) := -v x * (Real.exp (k.ratio (k.segment u r) x) *
    (k.segment u r).laplacian v x)
  have energy (r : ℝ) (hr : r ∈ Icc 0 1) :
      (k.segment u r).dirichlet ν v = ∫ x, J r x ∂k.probability ν := by
    rw [← pairing_self _ w ν hv, pairing, (hu.segment hr).probability_ratio w ν,
      integral_exp_density (k.continuous_ratio _), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp [J]; ring)
  have : IsFiniteMeasure (k.probability ν) := by
    cases isEmpty_or_nonempty X <;> infer_instance
  have int (r : ℝ) : Integrable (J r) (k.probability ν) :=
    ((a.continuous_test hv).neg.mul ((k.continuous_ratio _).rexp.mul
      ((k.segment u r).continuous_laplacian hv))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have expand : J s = fun x => ∑ i, A i s * J (t i) x := by
    funext x
    unfold J
    rw [interp v s hs x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [energy s hs, expand, integral_finsetSum _ (f := fun i x => A i s * J (t i) x)
    (fun i _ => (int _).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => by rw [energy _ (nodes i), integral_const_mul]

end ComplexCover.Potential
end Kahler
