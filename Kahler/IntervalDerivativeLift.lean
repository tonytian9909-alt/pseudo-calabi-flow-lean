module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Extending one-sided derivatives at the ends of a closed interval -/
@[expose] public section
namespace Kahler
open Set

/-- Continue along the tangent line at each endpoint. The velocity need
not be continuous, and no values of the original curve off the interval
are used. -/
theorem exists_interval_derivative_lift {s T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f v : ℝ → E} (st : s < T)
    (d : ∀ t ∈ Icc s T, HasDerivWithinAt f (v t) (Icc s T) t) :
    ∃ F : ℝ → E, EqOn F f (Icc s T) ∧ ∀ t ∈ Icc s T, HasDerivAt F (v t) t := by
  let line (a t : ℝ) := f a + (t-a) • v a
  have tangent (a : ℝ) : HasDerivAt (line a) (v a) a := by
    simpa only [one_smul] using
      (((hasDerivAt_id' a).sub_const a).smul_const (v a)).const_add (f a)
  let F (t : ℝ) := if t < s then line s t else if T < t then line T t else f t
  have eq : EqOn F f (Icc s T) := fun _ h => by simp [F, h.1.not_gt, h.2.not_gt]
  refine ⟨F,eq,fun t ht => ?_⟩
  have middle := (d t ht).congr_of_mem (fun _ hr => eq hr) ht
  rcases ht.1.eq_or_lt with rfl | left
  · have side : HasDerivWithinAt F (v s) (Iic s) s := by
      refine (tangent s).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
      intro y hy
      rcases (mem_Iic.mp hy).eq_or_lt with rfl | lt
      · simp [F, line, st.not_gt]
      · exact ite_eq_left lt
    have joined := side.union middle
    rw [Iic_union_Icc_eq_Iic st.le] at joined
    exact joined.hasDerivAt (Iic_mem_nhds st)
  rcases ht.2.eq_or_lt with rfl | right
  · have side : HasDerivWithinAt F (v t) (Ici t) t := by
      refine (tangent t).hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro y hy
      rcases (mem_Ici.mp hy).eq_or_lt with rfl | lt
      · simp [F, line, st.not_gt]
      · simp only [F, ite_eq_right (st.trans lt).not_gt, ite_eq_left lt]
    have joined := middle.union side
    rw [Icc_union_Ici_eq_Ici st.le] at joined
    exact joined.hasDerivAt (Ici_mem_nhds st)
  exact middle.hasDerivAt (Icc_mem_nhds left right)

end Kahler
