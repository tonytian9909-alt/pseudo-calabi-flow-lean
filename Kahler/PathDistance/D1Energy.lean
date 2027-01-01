module

public import Kahler.PathDistance.D1Path
public import Kahler.Energy.CoverMabuchi
import Kahler.Energy.CoverAubinFirstVariationLimit
import Kahler.CoverPartition
import Kahler.ChainBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # The Aubin–Mabuchi energy is 1-Lipschitz for the Darvas distance

The tangent norm bounds the first variation along a single smooth
piece. Passing to finite chains also deals with orientation changes.
Constant translations attain equality because the moving volumes
are probabilities.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter
open scoped Topology

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b u v : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]

namespace DarvasPath
variable (p : b.DarvasPath ν)

def energy (t : ℝ) := b.aubinMabuchi ν (p.u t) (p.φ t)

theorem energy_continuous : ContinuousOn p.energy (Icc 0 1) := by
  have c := a.time_continuousOn (φ := p.φ) (fun i => (p.smooth i).continuousOn)
  let F : C(↥(Icc (0:ℝ) 1) × X,ℝ) := ⟨fun z => p.φ z.1 z.2,
    c.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  have rep (t : Icc (0:ℝ) 1) : b.Represents (p.u t) (F.curry t) := p.rep _ t.property
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (F.curry.continuous.tendsto t) ε he] with s hs
  have e := (AubinLimit.ofRep ν (rep s)).dist_energy_le a.cutoffs (AubinLimit.ofRep ν (rep t))
  rw [AubinLimit.energy_ofRep,AubinLimit.energy_ofRep] at e
  exact e.trans_lt hs

theorem energy_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt p.energy (∫ x, p.velocity t x ∂(p.u t).probability ν) t := by
  classical
  let P (r : ℝ) : C(X,ℝ) :=
    if hr : r ∈ Icc (0:ℝ) 1 then ⟨p.φ r,a.continuous_test (p.rep _ hr).twice⟩ else 0
  have eq (r : ℝ) (hr : r ∈ Ioo 0 1) : ⇑(P r) = p.φ r := by
    simp only [P,dite_eq_left (Ioo_subset_Icc_self hr),ContinuousMap.coe_mk]
  have rep (r) (hr : r ∈ Ioo (0:ℝ) 1) : b.Represents (p.u r) (P r) :=
    (eq r hr).symm ▸ p.rep r (Ioo_subset_Icc_self hr)
  have d (r) (hr : r ∈ Ioo (0:ℝ) 1) (x : X) :
      HasDerivAt (fun s => P s x) (p.velocity r x) r := by
    refine ((p.deriv r (Ioo_subset_Icc_self hr) x).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact congrFun (eq s hs) _
  have dp := TimeIntegral.deriv_continuousMap (p := P) isOpen_Ioo ht
    (p.continuous.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) d
  have e := aubinMabuchi_derivWithinAt a.cutoffs ν (p := P) rep ht dp.hasDerivWithinAt
  refine (e.hasDerivAt (isOpen_Ioo.mem_nhds ht)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact congrArg (b.aubinMabuchi ν (p.u r)) (eq r hr).symm

theorem energy_le_length : dist (p.energy 0) (p.energy 1) ≤ p.length := by
  rw [dist_comm,dist_eq_norm]
  refine norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one p.energy_continuous
    (fun _ ht => (p.energy_deriv ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => ?_) p.integrable
  rw [(p.energy_deriv ht).deriv, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs

end DarvasPath

variable (ν) {f g : X → ℝ}

/-- One choice of potential energy at each vertex suffices, even when
adjacent pieces use different local representatives of the same scalar. -/
theorem Represents.energy_le_darvas (h : b.Represents u f) (k : b.Represents v g)
    (sf : a.SmoothScalar f) (sg : a.SmoothScalar g) :
    |b.aubinMabuchi ν u f - b.aubinMabuchi ν v g| ≤ b.darvasDistance ν f g := by
  have vertex (z : X → ℝ) : ∃ E : ℝ, ∀ w, b.Represents w z → E = b.aubinMabuchi ν w z := by
    by_cases hz : ∃ w, b.Represents w z
    · obtain ⟨w,p⟩ := hz
      refine ⟨b.aubinMabuchi ν w z,fun y q => ?_⟩
      obtain ⟨lo,hi⟩ := q.aubinMabuchi_bounds a.cutoffs ν p
      simp only [sub_self,Pi.zero_apply,integral_zero] at lo hi
      exact sub_eq_zero.mp (le_antisymm hi lo)
    exact ⟨0,fun w hw => (hz ⟨w,hw⟩).elim⟩
  choose E he using vertex
  have edge : ∀ x y r, 0 ≤ r → b.darvasEdge ν x y r → dist (E x) (E y) ≤ 1 * r := by
    rintro _ _ _ _ ⟨p,rfl,rfl,rfl⟩
    rw [one_mul,he _ _ (p.rep 0 (left_mem_Icc.mpr zero_le_one)),
      he _ _ (p.rep 1 (right_mem_Icc.mpr zero_le_one))]
    exact p.energy_le_length
  rw [← he _ _ h,← he _ _ k,← Real.dist_eq]
  refine le_csInf (b.darvas_linked ν ⟨sf,u,h⟩ ⟨sg,v,k⟩) fun r chain => ?_
  exact (Chain.map_bound edge chain).trans (one_mul _).le

/-- Translations by constants have exactly their ordinary real distance. -/
theorem darvas_shift (b : a.Potential) (hf : b.DarvasPoint f) (c : ℝ) :
    b.darvasDistance ν f (fun x => f x - c) = |c| := by
  obtain ⟨sf,u,h⟩ := hf
  have sg : a.SmoothScalar (fun x => f x - c) := fun i => (sf i).sub contDiffOn_const
  refine le_antisymm
    (b.darvas_le_of_bound ν ⟨sf,u,h⟩ ⟨sg,_,h.shift c⟩ fun x => ?_) ?_
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  · have bound := h.energy_le_darvas ν (h.shift c) sf sg
    rwa [h.aubinMabuchi_shift a.cutoffs ν,sub_sub_cancel] at bound

/-- The affine segment minimizes length between ordered endpoints. -/
theorem Represents.darvas_of_le (h : b.Represents u f) (k : b.Represents v g)
    (sf : a.SmoothScalar f) (sg : a.SmoothScalar g) (le : ∀ x, f x ≤ g x) :
    b.darvasDistance ν f g = b.aubinMabuchi ν v g - b.aubinMabuchi ν u f := by
  apply le_antisymm
  · obtain ⟨p,start,finish,metric,vel⟩ := b.darvas_affine_with ν h k sf sg
    refine (p.chain start finish).distance_le.trans_eq ?_
    rw [h.aubinMabuchi_cocycle a.cutoffs ν k,DarvasPath.length,metric]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have nn (x : X) : 0 ≤ (g - f) x := sub_nonneg.mpr (le x)
    simp only [vel t ht,abs_of_nonneg (nn _),segmentMean]
  · exact (le_abs_self _).trans ((k.energy_le_darvas ν h sg sf).trans (b.darvas_symm ν g f).le)

/-- A common constant majorant provides a two-piece path through that
constant. The intermediate point need not have energy zero. -/
theorem Represents.darvas_le_twice (h : b.Represents u f) (sf : a.SmoothScalar f)
    (energy : b.aubinMabuchi ν u f = 0) {A : ℝ} (upper : ∀ x, f x ≤ A) :
    b.darvasDistance ν 0 f ≤ 2 * A := by
  have z : a.SmoothScalar 0 := fun _ => contDiffOn_const
  have ze : b.aubinMabuchi ν b 0 = 0 := by simp [aubinMabuchi,segmentMean]
  have c : a.SmoothScalar (fun _ => A) := fun _ => contDiffOn_const
  have rep : b.Represents (b.shift (-A)) (fun _ => A) := by
    simpa only [Pi.zero_apply,zero_sub,neg_neg] using b.represents_self.shift (-A)
  have e : b.aubinMabuchi ν (b.shift (-A)) (fun _ => A) = A := by
    simpa only [Pi.zero_apply,ze,zero_sub,neg_neg] using
      b.represents_self.aubinMabuchi_shift a.cutoffs ν (-A)
  have right := h.darvas_of_le ν rep sf c upper
  rw [e,energy,sub_zero] at right
  have ha := right ▸ b.darvas_nonneg ν f (fun _ => A)
  refine (b.darvas_triangle ν ⟨z,b,b.represents_self⟩ ⟨c,_,rep⟩ ⟨sf,u,h⟩).trans_eq ?_
  rw [b.represents_self.darvas_of_le ν rep z c (fun _ => ha),b.darvas_symm ν _ f,right,
    ze,e,sub_zero,two_mul]

end Kahler.ComplexCover.Potential
