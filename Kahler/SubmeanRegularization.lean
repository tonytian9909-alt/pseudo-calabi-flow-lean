module

public import Kahler.SubmeanBall
public import Kahler.SubmeanTranslate
public import Kahler.MollifyAverage
public import Mathlib.Topology.Semicontinuity.Basic
import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.MollifyLocal
import Kahler.Pluripotential.PSHMollify
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Smooth upper approximants for bounded submean functions

On a compact subset of the domain, first take a ball mean. This gives a
continuous PSH majorant even for discontinuous data. A subsequent smooth
convolution stays close to that majorant and preserves its range. A small
constant shift gives strict separation from both obstacles.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] {u h : E → ℝ} {K : Set E}

/-- A strict gap on a compact set is uniform even when the argument of
the lower obstacle varies slightly outside the compact set. -/
theorem usc_uniform_gap (ck : IsCompact K) (usc : UpperSemicontinuous u) (ch : Continuous h)
    (gap : ∀ x ∈ K, u x < h x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ closedBall x δ, u y + δ < h x := by
  let D := {p : E × E × ℝ | u (p.1 - p.2.1) < h p.1 - p.2.2}
  have op : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨a,ha,hb⟩ := exists_between (show u (p.1-p.2.1) < h p.1 - p.2.2 from hp)
    have co : Continuous (fun p : E × E × ℝ => p.1 - p.2.1) := by fun_prop
    have c : Continuous (fun p : E × E × ℝ => h p.1 - p.2.2) := by fun_prop
    filter_upwards [(usc.comp co) p a ha, c.continuousAt.eventually (lt_mem_nhds hb)]
      with q h₁ h₂ using lt_trans h₁ h₂
  have cover : K ×ˢ {((0,0) : E × ℝ)} ⊆ D := by
    rintro ⟨x,q⟩ ⟨hx,hq⟩
    change q = (0,0) at hq
    subst q
    simpa [D] using gap x hx
  obtain ⟨V,W,_,ow,kv,zero,fit⟩ := generalized_tube_lemma ck isCompact_singleton op cover
  obtain ⟨δ,hd,room⟩ := nhds_basis_closedBall.mem_iff.mp (ow.mem_nhds (zero (mem_singleton _)))
  refine ⟨δ,hd,fun x hx y hy => ?_⟩
  have mem : (x-y,δ) ∈ closedBall ((0,0) : E × ℝ) δ := by
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right,dist_zero_right,Real.norm_eq_abs,abs_of_pos hd,
      ← dist_eq_norm,dist_comm]
    exact max_le (mem_closedBall.mp hy) le_rfl
  have e : u (x-(x-y)) < h x - δ := fit (Set.mk_mem_prod (kv hx) (room mem))
  rw [sub_sub_cancel] at e
  exact lt_sub_iff_add_lt.mp e

section
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A local range bound suffices, independently of the cutoff away from
the support of the translated kernel. -/
theorem Mollify.smooth_mem_unit_interval (ν : Measure E) [ν.IsAddHaarMeasure]
    (b : ContDiffBump (0:E)) {x : E} {f : E → ℝ}
    (bd : ∀ y ∈ closedBall x b.rOut, f y ∈ Icc (0:ℝ) 1) :
    Mollify.smooth ν b f x ∈ Icc (0:ℝ) 1 := by
  have m (y : ↥(closedBall (0:E) b.rOut)) : f (x-y.val) ∈ Icc (0:ℝ) 1 := by
    apply bd
    rw [mem_closedBall_iff_norm,sub_sub_cancel_left,norm_neg]
    exact mem_closedBall_zero_iff.mp y.property
  rw [Mollify.smooth_eq_average]
  constructor
  · exact integral_nonneg fun y => (m y).1
  · exact (integral_mono_of_nonneg (ae_of_all _ fun y => (m y).1) (integrable_const (1:ℝ))
      (ae_of_all _ fun y => (m y).2)).trans_eq (by simp)

end

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

/-- Smooth approximation of a continuous PSH function with no loss of
the unit interval bounds on the prescribed compact set. -/
theorem ContinuousPSHOn.smooth_unit_interval (p : ContinuousPSHOn U u)
    (ν : Measure E) [ν.IsAddHaarMeasure] (op : IsOpen U)
    (ck : IsCompact K) (sub : K ⊆ U) (bd : ∀ x ∈ U, u x ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ContinuousPSHOn K g ∧
      ∀ x ∈ K, g x ∈ Icc (0:ℝ) 1 ∧ |g x-u x| ≤ ε := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨L,cl,near,_,approx⟩ := Mollify.local_approximation ν p.cont op ck sub
  obtain ⟨b,f,hf,room,sm,close⟩ := approx ε he
  have incl : K ⊆ L := near.trans interior_subset
  refine ⟨_,sm,(p.mollify ν cl b hf room).mono incl,fun x hx => ⟨?_,close x (incl hx)⟩⟩
  apply Mollify.smooth_mem_unit_interval
  obtain ⟨inc,eq⟩ := room x (incl hx)
  intro y hy
  rw [eq hy]
  exact bd _ (inc hy)

/-- Separate an upper semicontinuous submean function from a continuous
strict upper bound by a shifted smooth PSH function. The final clause
retains any upper bound valid on the ε-ball, with additive error ε. -/
theorem CircleSubmeanOn.smooth_between (p : CircleSubmeanOn U u)
    (ν : Measure E) [ν.IsAddHaarMeasure] (op : IsOpen U)
    (ck : IsCompact K) (sub : K ⊆ U) (usc : UpperSemicontinuous u)
    (bd : ∀ x, u x ∈ Icc (0:ℝ) 1) (ch : Continuous h)
    (gap : ∀ x ∈ K, u x < h x) {ε : ℝ} (he : 0 < ε) :
    ∃ (g : E → ℝ) (d : ℝ),
      (ContDiff ℝ ∞ g ∧ ContinuousPSHOn (interior K) g ∧ ∀ x ∈ K, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ K, u x < g x + d ∧ g x + d < h x ∧
        ∀ a : ℝ, (∀ y ∈ closedBall x ε, u y ≤ a) → g x + d ≤ a + ε := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨D,hD,margin⟩ := usc_uniform_gap ck usc ch gap
  let δ := min D ε
  have hd : 0 < δ := lt_min hD he
  obtain ⟨Q,cq,kq,qu⟩ := exists_compact_between ck op sub
  obtain ⟨s,hs,fit⟩ := cq.exists_cthickening_subset_open op qu
  let r := min δ s
  have hr : 0 < r := lt_min hd hs
  have inside (x) (hx : x ∈ interior Q) : closedBall x r ⊆ U :=
    (closedBall_subset_closedBall (min_le_right δ s)).trans
      ((closedBall_subset_cthickening (interior_subset hx) s).trans fit)
  let F (x) := ⨍ y in closedBall (0:E) r, u (x-y) ∂ν
  have cf : Continuous F := continuous_ball_mean ν usc.measurable bd hr
  have pf : ContinuousPSHOn (interior Q) F :=
    (p.ball_mean usc.measurable bd ν hr inside).psh cf.continuousOn
  have upper (x : E) : ∃ y ∈ closedBall x r, F x ≤ u y := by
    have integ : IntegrableOn (fun z => u (x-z)) (closedBall (0:E) r) ν :=
      IntegrableOn.of_bound measure_closedBall_lt_top
        (usc.measurable.comp ((continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
        1 (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bd _).1]; exact (bd _).2)
    obtain ⟨z,hz,cap⟩ := exists_setAverage_le (measure_closedBall_pos ν 0 hr).ne'
      measure_closedBall_lt_top.ne integ
    refine ⟨x-z,?_,cap⟩
    rw [mem_closedBall_iff_norm,sub_sub_cancel_left,norm_neg]
    exact mem_closedBall_zero_iff.mp hz
  have fbd (x) (_ : x ∈ interior Q) : F x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨y,_,cap⟩ := upper x
    exact ⟨average_nonneg (fun z => (bd (x-z)).1),cap.trans (bd y).2⟩
  obtain ⟨g,sm,ph,close⟩ := pf.smooth_unit_interval ν isOpen_interior ck kq fbd
    (show 0 < δ/8 from div_pos hd (by norm_num))
  refine ⟨g,δ/2,⟨sm,ph.mono interior_subset,fun x hx => (close x hx).1⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,cap⟩ := upper x
  have mem : y ∈ closedBall x δ := closedBall_subset_closedBall (min_le_left δ s) hy
  have dD : δ ≤ D := min_le_left _ _
  have de : δ ≤ ε := min_le_right _ _
  have lo : u x ≤ F x := p.le_ball_mean ν usc.measurable bd hr (inside x (kq hx))
  have marg := margin x hx y (closedBall_subset_closedBall dD mem)
  obtain ⟨low,up⟩ := abs_le.mp (close x hx).2
  refine ⟨by linarith only [lo,low,hd], by linarith only [up,cap,marg,dD,hd],fun a ha => ?_⟩
  linarith only [up,cap,ha y (closedBall_subset_closedBall de mem),de,hd]

end Kahler
