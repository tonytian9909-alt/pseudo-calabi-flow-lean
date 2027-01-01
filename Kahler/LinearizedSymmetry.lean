module

public import Kahler.LinearizedTest
import Mathlib.Tactic.NormNum

/-! # Differentiating Green's symmetry in a Kähler direction

Differentiate Green's symmetry along a variation with velocity T.
For constant trace, the volume derivative contributes a multiple
of the original equality. The general derivative keeps the trace
inside the integral.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Set TimeIntegral MatrixCalculus MeasureTheory
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {T : a.Form} {u : ℝ → a.Potential} {I : Set ℝ} {m : ℝ}

theorem lapPair_deriv (f h : a.Test4)
    (ht : T.LocallyHessian) (ho : IsOpen I) (h₀ : 0 ∈ I)
    (hu : u 0 = b) (hm : ∀ s ∈ I, ∀ i y, y ∈ (a.e i).source →
      (u s).metric i y = b.metric i y + s • T.coeff i y) :
    HasDerivAt (fun s => ∫ x, f.val x * (u s).laplacian h.val x ∂(u s).volume ν)
      (∫ x, f.val x * (b.formTrace T x * b.laplacian h.val x -
        T.contractTest b h x) ∂b.volume ν) 0 := by
  let := b.volume_finite ν
  let g := b.lapDensity u h.val
  let j (s : ℝ) (x : M) := f.val x * g s x
  let k (s : ℝ) (x : M) := f.val x * speed g s x
  have hi := ho.mem_nhds h₀
  have ht₀ : (0:ℝ) ∈ interior I := mem_interior_iff_mem_nhds.mpr hi
  have cg := a.time_regular (I := I) (φ := g)
    (fun i => (b.lapDensity_smooth hm ht (h := h.val)
      (fun j => (h.property j).of_le (by norm_num)) i).mono
        (prod_mono interior_subset Subset.rfl))
  have cg' := cg.1
  rw [ho.interior_eq] at cg'
  have cf : Continuous f.val := a.continuous_test (fun i => (f.property i).of_le (by norm_num))
  have cj : ContinuousOn (Function.uncurry j) (I ×ˢ univ) :=
    (cf.comp continuous_snd).continuousOn.mul cg'
  have ck : ContinuousOn (Function.uncurry k) (interior I ×ˢ univ) :=
    (cf.comp continuous_snd).continuousOn.mul cg.2.1
  have d := integral_deriv (ν := b.volume ν) cj ck
    (fun s hs x => (cg.2.2 s hs x).hasDerivAt.const_mul _) ht₀
  have e : (fun s => ∫ x, f.val x * (u s).laplacian h.val x ∂(u s).volume ν) =
      fun s => ∫ x, j s x ∂b.volume ν := by
    funext s
    rw [b.volume_ratio ν (u s), integral_exp_density (b.continuous_ratio _)]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  have r (x : M) : speed g 0 x = b.formTrace T x * b.laplacian h.val x -
      T.contractTest b h x := (b.lapDensity_deriv (h := h.val) hm hi hu x).deriv
  rw [e]
  simpa only [k,r] using d

include w
theorem integral_lapPair_symm (ht : T.LocallyHessian) (f h : a.Test4) :
    (∫ x, f.val x * (b.formTrace T x * b.laplacian h.val x - T.contractTest b h x) ∂b.volume ν) =
      ∫ x, h.val x * (b.formTrace T x * b.laplacian f.val x - T.contractTest b f x) ∂b.volume ν := by
  obtain ⟨I,ho,h₀,u,hu,hm⟩ := b.form_path ht
  have sym (g : a.Potential) :
      (∫ x, f.val x * g.laplacian h.val x ∂g.volume ν) =
        ∫ x, h.val x * g.laplacian f.val x ∂g.volume ν :=
    g.integral_laplacian_symm (fun i => (h.property i).of_le (by norm_num))
      (fun i => (f.property i).of_le (by norm_num)) w ν
  exact (b.lapPair_deriv ν f h ht ho h₀ hu hm).unique
    ((b.lapPair_deriv ν h f ht ho h₀ hu hm).congr_of_eventuallyEq
      (Eventually.of_forall fun s => sym (u s)))

theorem integral_contractTest_symm (ht : T.LocallyHessian)
    (hc : ∀ x, b.formTrace T x = m) (f h : a.Test4) :
    (∫ x, f.val x * T.contractTest b h x ∂b.volume ν) =
      ∫ x, h.val x * T.contractTest b f x ∂b.volume ν := by
  let := b.volume_finite ν
  have reg (z : a.Test4) i := (z.property i).of_le (show 2 ≤ (4 : WithTop ℕ∞) by norm_num)
  have split (p q : a.Test4) :
      (∫ x, p.val x * (b.formTrace T x * b.laplacian q.val x - T.contractTest b q x) ∂b.volume ν) =
        m * (∫ x, p.val x * b.laplacian q.val x ∂b.volume ν) -
          ∫ x, p.val x * T.contractTest b q x ∂b.volume ν := by
    have cp := a.continuous_test (reg p)
    have i₁ : Integrable (fun x => p.val x * b.laplacian q.val x) (b.volume ν) :=
      (cp.mul (b.continuous_laplacian (reg q))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i₂ : Integrable (fun x => p.val x * T.contractTest b q x) (b.volume ν) :=
      (cp.mul (T.contractTest b q).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [hc,mul_sub,mul_left_comm (p.val _) m]
    rw [integral_sub (i₁.const_mul _) i₂,integral_const_mul]
  have d := b.integral_lapPair_symm w ν ht f h
  rw [split f h, split h f, b.integral_laplacian_symm (reg h) (reg f) w ν] at d
  exact sub_right_injective d

end Kahler.ComplexCover.Potential
