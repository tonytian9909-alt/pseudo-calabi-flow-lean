module

public import Kahler.Parabolic.ParabolicResponse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Duhamel's formula for a fixed heat operator

Integrate the weak equation on each homogeneous trajectory and reverse
the integrals on the time triangle. The resulting primitive supplies
both one-sided derivatives without differentiating the forcing.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set Function MeasureTheory
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reverse time integration over a closed triangle. -/
theorem integral_triangle {g : ℝ → ℝ → F} (hg : Continuous (uncurry g))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0:ℝ)..t, ∫ s in (0:ℝ)..r, g r s) =
      ∫ s in (0:ℝ)..t, ∫ r in s..t, g r s := by
  let J := Icc (0:ℝ) t
  let S := {z : ℝ × ℝ | z.2 ≤ z.1}
  let G := S.indicator (uncurry g)
  have hi : Integrable G ((volume.restrict J).prod (volume.restrict J)) := by
    apply Integrable.indicator _ (measurableSet_le measurable_snd measurable_fst)
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ r in J, ∫ s in J, G (r,s) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have eq : J ∩ Iic r = Icc 0 r :=
        Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hr.2⟩,h.2⟩⟩
      change (∫ s in (0:ℝ)..r, g r s) = ∫ s in J, (Iic r).indicator (g r) s
      rw [setIntegral_indicator measurableSet_Iic, eq, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hr.1]
    _ = ∫ s in J, ∫ r in J, G (r,s) :=
      integral_integral_swap (f := fun r s => G (r,s)) hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have eq : J ∩ Ici s = Icc s t :=
        Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
      change (∫ r in J, (Ici s).indicator (fun r => g r s) r) = ∫ r in s..t, g r s
      rw [setIntegral_indicator measurableSet_Ici, eq, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hs.2]

variable [CompleteSpace E] [CompleteSpace F] {ι D : E →L[ℝ] F}

omit [CompleteSpace E] in
theorem Solves.integral_homogeneous {a : E} {u : ℝ → E}
    (h : Solves ι D 1 a 0 u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ r in (0:ℝ)..t, D (u r)) = ι (u t) - ι a := by
  have c := h.cont.mono (Icc_subset_Icc_right ht.2)
  rw [← h.initial]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (ι.continuous.comp_continuousOn c) ?_
    ((D.continuous.comp_continuousOn c).intervalIntegrable_of_Icc ht.1)
  intro r hr
  have m : Icc (0:ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1 (hr.2.trans_le ht.2)
  simpa only [Pi.zero_apply,add_zero,Function.comp_def] using
    (h.deriv r (mem_of_mem_nhds m)).hasDerivAt m

private theorem solves_triangle {G : ℝ → ℝ → E} (cg : Continuous (uncurry G))
    {q : ℝ → E} (hq : ContinuousOn q (Icc 0 1))
    (eq : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 t,
      (∫ r in s..t, D (G r s)) = ι (G t s) - ι (q s)) :
    Solves ι D 1 0 (fun t => ι (q t)) (fun t => ∫ s in (0:ℝ)..t, G t s) := by
  let v (t : ℝ) := ∫ s in (0:ℝ)..t, G t s
  have cv : Continuous v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cg continuous_id
  have cq : ContinuousOn (fun t => ι (q t)) (Icc 0 1) := ι.continuous.comp_continuousOn hq
  have cd : Continuous (fun t => D (v t)) := D.continuous.comp cv
  have row (t : ℝ) : Continuous (G t) := cg.comp (continuous_const.prodMk continuous_id)
  have primitive (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (∫ r in (0:ℝ)..t, D (v r) + ι (q r)) = ι (v t) := by
    have iq := (cq.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have moved (r : ℝ) : D (v r) = ∫ s in (0:ℝ)..r, D (G r s) :=
      (D.intervalIntegral_comp_comm ((row r).intervalIntegrable _ _)).symm
    rw [intervalIntegral.integral_add (cd.intervalIntegrable _ _) iq]
    simp_rw [moved]
    rw [integral_triangle (g := fun r s => D (G r s)) (D.continuous.comp cg) ht.1,
      intervalIntegral.integral_congr (show EqOn _ (fun s => ι (G t s) - ι (q s))
        (uIcc 0 t) from by rw [uIcc_of_le ht.1]; exact eq t ht),
      intervalIntegral.integral_sub (f := fun s => ι (G t s))
        ((ι.continuous.comp (row t)).intervalIntegrable _ _) iq,
      sub_add_cancel, ι.intervalIntegral_comp_comm ((row t).intervalIntegrable _ _)]
  refine ⟨cv.continuousOn, intervalIntegral.integral_same, cq, ?_⟩
  intro t ht
  have reg := cd.continuousOn.add cq
  let : Fact (t ∈ Icc (0:ℝ) 1) := ⟨ht⟩
  have d := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0:ℝ) 1)
    ((reg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (reg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (reg t ht)
  exact d.congr_of_mem (fun r hr => (primitive r hr).symm) ht

/-- Superpose a continuous family of homogeneous trajectories. Only the
initial values along the path `q` need admit such trajectories. -/
theorem duhamel_family {R : ℝ → ℝ → E} {q : ℝ → E}
    (cont : ContinuousOn (uncurry R) (Icc 0 1 ×ˢ Icc 0 1))
    (sol : ∀ s ∈ Icc (0:ℝ) 1, Solves ι D 1 (q s) 0 (fun r => R r s))
    (hq : ContinuousOn q (Icc 0 1)) :
    ∃ v, Solves ι D 1 0 (fun t => ι (q t)) v ∧
      ∀ t ∈ Icc (0:ℝ) 1, v t = ∫ s in (0:ℝ)..t, R (t-s) s := by
  let clip (r : ℝ) := max 0 (min 1 r)
  have cp : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have mem (r) : clip r ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have fix (r) (hr : r ∈ Icc (0:ℝ) 1) : clip r = r :=
    (congrArg (max 0) (min_eq_right hr.2)).trans (max_eq_right hr.1)
  let G (r s : ℝ) := R (clip (r-s)) (clip s)
  have cg : Continuous (uncurry G) :=
    cont.comp_continuous ((cp.comp (continuous_fst.sub continuous_snd)).prodMk
      (cp.comp continuous_snd)) (fun _ => ⟨mem _,mem _⟩)
  have diff (r s : ℝ) (hr : r ≤ 1) (hs : s ∈ Icc 0 r) : r-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans hr⟩
  have val (r s : ℝ) (hr : r ≤ 1) (hs : s ∈ Icc 0 r) : G r s = R (r-s) s := by
    unfold G
    rw [fix _ (diff r s hr hs), fix s ⟨hs.1,hs.2.trans hr⟩]
  refine ⟨_, solves_triangle cg hq ?_, ?_⟩
  · intro t ht s hs
    have e : EqOn (fun r => D (G r s)) (fun r => D (R (r-s) s)) (uIcc s t) := by
      rw [uIcc_of_le hs.2]
      intro r hr
      exact congrArg D (val r s (hr.2.trans ht.2) ⟨hs.1,hr.1⟩)
    rw [intervalIntegral.integral_congr e,
      intervalIntegral.integral_comp_sub_right (fun r => D (R r s)) s, sub_self,
      val t s ht.2 hs]
    exact (sol s ⟨hs.1, hs.2.trans ht.2⟩).integral_homogeneous (diff t s ht.2 hs)
  · intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => val t s ht.2 hs

theorem duhamel_of_homogeneous {R : ℝ → E → E} {C : ℝ}
    (cont : ContinuousOn (fun p : ℝ × E => R p.1 p.2) (Icc 0 1 ×ˢ univ))
    (sol : ∀ a, Solves ι D 1 a 0 (fun t => R t a))
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ a, ‖R t a‖ ≤ C * ‖a‖)
    (q : ℝ → E) (hq : ContinuousOn q (Icc 0 1)) :
    ∃ v, Solves ι D 1 0 (fun t => ι (q t)) v ∧
      ∀ t ∈ Icc (0:ℝ) 1, ‖v t‖ ≤ C * ∫ s in (0:ℝ)..t, ‖q s‖ := by
  have ct : ContinuousOn (fun z : ℝ × ℝ => R z.1 (q z.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    cont.comp (continuousOn_fst.prodMk (hq.comp continuousOn_snd mapsTo_snd_prod))
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  obtain ⟨v,hv,eq⟩ := duhamel_family (R := fun r s => R r (q s)) ct (fun s _ => sol (q s)) hq
  refine ⟨v, hv, fun t ht => ?_⟩
  rw [eq t ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall ?_)
    ((continuousOn_const.mul (hq.norm.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc
      ht.1)
  exact fun s hs => bound _ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩ _

end Kahler.Parabolic
