module

public import PCF.C0Estimate.CoverCylinder
public import PCF.C0Estimate.CoverZeroth
import Mathlib.Tactic.Linarith

/-! # From the second density moment to a pointwise density bound

This is the part of Tian–Zheng, arXiv:2610.34340, Proposition 3.2
used for long-time existence. The moving median gives a direct
pressure bound, so the barriers can start at the left endpoint.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory Set

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)
include mean

/-- One constant works for all windows up to the given length. The
bound is closed at the right endpoint by continuity, even when this
endpoint is not in the interior of the original time domain. -/
theorem weighted_density (normal : d.Normalized ν) (tr : d.Trace) (ends : d.ThroughBoundary)
    (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν))
    {B L : ℝ} (hb : 0 < B) (hl : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ I, m.Solution φ I → ∀ s T, s < T → T - s ≤ L →
      Icc s T ⊆ I → (∀ t ∈ Icc s T, m.moment (φ t) ≤ B) →
      ∀ t ∈ Icc s T, ∀ x, |(t-s) * m.F (φ t) x| ≤ C := by
  obtain ⟨U,D,hu,hd,zeroth⟩ := d.zeroth_of_moment ν mean normal hp hs hb
  obtain ⟨C,hc,cyl⟩ := d.cylinder tr ends hl hu hd hb.le
  refine ⟨C,hc,fun φ I sol s T hst len sub mom t ht x => ?_⟩
  have cont : ContinuousOn (fun r => m.F (φ r) x) (Icc s T) :=
    (ends.density φ I sol.1).comp (f := fun r => (r,x))
      (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,mem_univ _⟩)
  have ct : ContinuousOn (fun r => |(r-s) * m.F (φ r) x|) (Icc s T) :=
    ((continuousOn_id.sub continuousOn_const).mul cont).abs
  have closed := ct.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := C))
  have short : Ico s T ⊆ Icc s T ∩ (fun r => |(r-s) * m.F (φ r) x|) ⁻¹' Iic C := by
    intro r hr
    have incl : Icc s r ⊆ Icc s T := Icc_subset_Icc le_rfl hr.2.le
    have inside : Ioc s r ⊆ interior I := by
      apply Subset.trans _ (interior_mono sub)
      rw [interior_Icc]
      exact fun _ hy => ⟨hy.1, hy.2.trans_lt hr.2⟩
    refine ⟨Ico_subset_Icc_self hr, cyl φ I sol s r hr.1
      ((sub_le_sub hr.2.le (le_refl s)).trans len) (incl.trans sub) inside ?_ x⟩
    intro q hq y
    have bound := mom q (incl hq)
    have z := zeroth _ bound y
    exact ⟨z.1,z.2,(d.entropy_le_moment ν mean _).trans bound⟩
  exact (closure_minimal short closed (show t ∈ closure (Ico s T) by
    rwa [closure_Ico hst.ne])).2

/-- The density estimate needed in the unified flow argument. -/
theorem waiting (normal : d.Normalized ν) (tr : d.Trace) (ends : d.ThroughBoundary)
    (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν)) :
    Waiting m := by
  intro B L δ hb hδ hL
  have hl := hδ.trans hL
  obtain ⟨C,_,bound⟩ := d.weighted_density ν mean normal tr ends hp hs hb hl
  refine ⟨C/δ, fun φ I sol s sub mom t ht x => ?_⟩
  have elapsed : δ ≤ t - s := le_sub_iff_add_le'.mpr ht.1
  have z := bound φ I sol s (s+L) (lt_add_of_pos_right s hl)
    (by rw [add_sub_cancel_left]) sub mom t
    ⟨(lt_add_of_pos_right s hδ).le.trans ht.1, ht.2⟩ x
  rw [abs_mul, abs_of_pos (hδ.trans_le elapsed)] at z
  rw [le_div_iff₀' hδ]
  exact (mul_le_mul_of_nonneg_right elapsed (abs_nonneg _)).trans z

end PCF.Flow.Model.InCharts
