module

public import Mathlib.Topology.Semicontinuity.Basic

/-! # Relative extremal functions before and after upper regularization

The obstacle is imposed pointwise on H. Taking the least upper
semicontinuous majorant preserves it in the interior. None of these
operations requires that the regularization belong to the test class.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set Filter
open scoped Topology

variable {X : Type*} {P : (X → ℝ) → Prop} {H : Set X} {x : X} {u : X → ℝ}

/-- Pointwise supremum with the negative normalization of the obstacle. -/
def relativeSup (P : (X → ℝ) → Prop) (H : Set X) (x : X) : ℝ :=
  sSup {a | ∃ u, P u ∧ (∀ y, u y ≤ 0) ∧ (∀ y ∈ H, u y ≤ -1) ∧ u x = a}

theorem le_relativeSup (hu : P u) (nonpos : ∀ y, u y ≤ 0)
    (obstacle : ∀ y ∈ H, u y ≤ -1) : u ≤ relativeSup P H := by
  intro x
  refine le_csSup ⟨0,?_⟩ ⟨u,hu,nonpos,obstacle,rfl⟩
  rintro _ ⟨v,_,hv,_,rfl⟩
  exact hv x

theorem relativeSup_nonpos (P : (X → ℝ) → Prop) (H : Set X) (x : X) :
    relativeSup P H x ≤ 0 := by
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨v,_,hv,_,rfl⟩
  exact hv x

theorem relativeSup_mem (const : P (fun _ => -1)) (H : Set X) (x : X) :
    relativeSup P H x ∈ Icc (-1 : ℝ) 0 :=
  ⟨le_relativeSup const (fun _ => neg_nonpos.mpr zero_le_one) (fun _ _ => le_rfl) x,
    relativeSup_nonpos P H x⟩

theorem relativeSup_le (const : P (fun _ => -1)) {c : ℝ}
    (bd : ∀ u, P u → (∀ y, u y ≤ 0) → (∀ y ∈ H, u y ≤ -1) → u x ≤ c) :
    relativeSup P H x ≤ c := by
  refine csSup_le ⟨-1,fun _ => -1,const,fun _ => neg_nonpos.mpr zero_le_one,
    fun _ _ => le_rfl,rfl⟩ ?_
  rintro _ ⟨v,hv,top,obs,rfl⟩
  exact bd v hv top obs

theorem relativeSup_eq_neg_one (const : P (fun _ => -1)) (hx : x ∈ H) :
    relativeSup P H x = -1 :=
  le_antisymm (relativeSup_le const fun _ _ _ obs => obs x hx) (relativeSup_mem const H x).1

variable [TopologicalSpace X] {f h k : X → ℝ}

structure UpperRegularization (f h : X → ℝ) : Prop where
  usc : UpperSemicontinuous h
  major : f ≤ h
  least : ∀ w, UpperSemicontinuous w → f ≤ w → h ≤ w

/-- The infimum over all upper semicontinuous majorants is bounded
below at x by f(x), even if f is unbounded below on X. -/
theorem exists_upperRegularization_of_majorant (usc : UpperSemicontinuous k)
    (major : f ≤ k) : ∃ h, UpperRegularization f h := by
  let W := {w : X → ℝ // UpperSemicontinuous w ∧ f ≤ w}
  have : Nonempty W := ⟨k,usc,major⟩
  have lower (x : X) : BddBelow (range fun w : W => w.val x) := by
    refine ⟨f x,?_⟩
    rintro _ ⟨w,rfl⟩
    exact w.property.2 x
  exact ⟨fun x => ⨅ w : W, w.val x,
    upperSemicontinuous_ciInf lower (fun w => w.property.1),
    fun x => le_ciInf (fun w => w.property.2 x),
    fun w hw hm x => ciInf_le (lower x) ⟨w,hw,hm⟩⟩

theorem exists_upperRegularization {C : ℝ} (bd : ∀ x, f x ≤ C) :
    ∃ h, UpperRegularization f h :=
  exists_upperRegularization_of_majorant (upperSemicontinuous_const (z := C)) bd

theorem UpperRegularization.unique (r : UpperRegularization f h) (s : UpperRegularization f k) :
    h = k :=
  le_antisymm (r.least k s.usc s.major) (s.least h r.usc r.major)

/-- A local upper semicontinuous majorant also bounds the regularization
at the centre. Patch the smaller majorant to h on an open neighbourhood. -/
theorem UpperRegularization.le_of_eventually_le (r : UpperRegularization f h)
    (usc : UpperSemicontinuous k) (near : f ≤ᶠ[𝓝 x] k) : h x ≤ k x := by
  classical
  let U := interior {y | f y ≤ k y}
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr near
  let w (y : X) := if y ∈ U then min (h y) (k y) else h y
  have low (y : X) : w y ≤ h y := by unfold w; split <;> simp
  have hw : UpperSemicontinuous w := by
    intro y b hb
    by_cases hy : y ∈ U
    · simp only [w,ite_eq_left hy] at hb
      filter_upwards [isOpen_interior.mem_nhds hy,(r.usc.inf usc) y b hb] with z hz lt
      change z ∈ U at hz
      simpa only [w,ite_eq_left hz] using lt
    · simp only [w,ite_eq_right hy] at hb
      exact (r.usc y b hb).mono fun z hz => (low z).trans_lt hz
  refine (r.least w hw ?_ x).trans (by simp [w,hx])
  intro y
  unfold w
  split
  · exact le_min (r.major y) (interior_subset ‹y ∈ U›)
  · exact r.major y

theorem relativeSup_regularization (P : (X → ℝ) → Prop) (H : Set X) :
    ∃! h, UpperRegularization (relativeSup P H) h := by
  obtain ⟨h,r⟩ := exists_upperRegularization (relativeSup_nonpos P H)
  exact ⟨h,r,fun _ s => s.unique r⟩

namespace UpperRegularization
variable (r : UpperRegularization (relativeSup P H) h)
include r

theorem mem (const : P (fun _ => -1)) (x : X) : h x ∈ Icc (-1 : ℝ) 0 :=
  ⟨(relativeSup_mem const H x).1.trans (r.major x),
    r.least _ upperSemicontinuous_const (relativeSup_nonpos P H) x⟩

/-- The constant obstacle is a majorant on the interior alone. -/
theorem eq_neg_one (const : P (fun _ => -1)) (hx : x ∈ interior H) : h x = -1 := by
  refine le_antisymm (r.le_of_eventually_le upperSemicontinuous_const ?_) (r.mem const x).1
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (relativeSup_eq_neg_one const hy).le

theorem exceptional_subset (const : P (fun _ => -1)) :
    {x ∈ H | h x > -1} ⊆ {x | relativeSup P H x < h x} := by
  intro x hx
  exact (r.major x).lt_of_ne fun eq => hx.2.ne (by
    rw [← eq,relativeSup_eq_neg_one const hx.1])

end UpperRegularization
end Kahler.InverseCapacity
