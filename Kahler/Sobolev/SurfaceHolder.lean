module

public import Kahler.Sobolev.SurfaceFourth
public import Kahler.ChartFirstBound
public import Kahler.GlobalMorrey
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

/-! # Hölder seminorm control by the geometric W²,² norm on a complex curve

The only Sobolev estimate used is the first order inequality at the
fixed background. The coordinate bounds and the global Morrey constant
are uniform on the entire unit ball.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem holder_of_w22_unit {α H : ℝ}
    (unit : ∀ f, a.Twice f → b.sobolevW22 ν f ≤ 1 → ∀ x y,
      |f x - f y| ≤ H * dist x y ^ α)
    (f : M → ℝ) (hf : a.Twice f) (x y : M) :
    |f x - f y| ≤ H * b.sobolevW22 ν f * dist x y ^ α := by
  rcases (b.sobolevW22_nonneg ν f).eq_or_lt with hz | pos
  · rw [(b.sobolevW22_eq_zero_iff ν hf).mp hz.symm]
    simp
  let t := (b.sobolevW22 ν f)⁻¹
  have reg : a.Twice (t • f) := fun i => (hf i).const_smul t
  have pt : 0 < t := inv_pos.mpr pos
  have norm : b.sobolevW22 ν (t • f) ≤ 1 := by
    rw [b.sobolevW22_smul ν hf,Real.norm_eq_abs,abs_of_pos pt,inv_mul_cancel₀ pos.ne']
  have u := unit _ reg norm x y
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos pt] at u
  simpa only [mul_assoc,mul_left_comm,mul_comm] using (inv_mul_le_iff₀ pos).mp u

theorem holder_of_sobolev_two (one : Fintype.card ι = 1)
    (lip : ∀ i, ChartBiLip (a.e i)) {C : ℝ} (hc : 0 ≤ C)
    (s : (b.energyFamily w ν b.origin).Sobolev 2 C) :
    ∃ H : ℝ, 0 < H ∧ ∀ f, a.Twice f → ∀ x y,
      |f x - f y| ≤ H * b.sobolevW22 ν f * dist x y ^ (1/2 : ℝ) := by
  let S := {f | a.Twice f ∧ b.sobolevW22 ν f ≤ 1}
  have reg : ∀ f ∈ S, ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source :=
    fun _ hf i => (hf.1 i).of_le (by decide)
  have exp : Morrey.exponent (ι → ℂ) 4 = 1/2 := by
    norm_num [Morrey.exponent,Module.finrank_pi_fintype,Complex.finrank_real_complex,one]
  have caps (i : κ) (D : Set (ι → ℂ)) (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ f ∈ S, Morrey.FirstBound ν D 4 A (f ∘ a.e i) := by
    obtain ⟨A,hA,bound⟩ := b.chart_firstBound ν i hd sub (sq_nonneg (C * 2))
    refine ⟨A,hA,fun f hf => ?_⟩
    obtain ⟨val,grad⟩ := b.unit_fourth w ν hc s hf.1 hf.2
    exact bound f hf.1 val grad
  obtain ⟨L,_,bound⟩ := global_morrey ν lip reg (by norm_num : (1:ℝ) ≤ 4)
    (by rw [exp]; norm_num) caps
  rw [exp] at bound
  refine ⟨max 1 L,lt_max_of_lt_left zero_lt_one,b.holder_of_w22_unit ν ?_⟩
  intro f hf unit x y
  exact (bound f ⟨hf,unit⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg dist_nonneg _))

end Kahler.ComplexCover.Potential
