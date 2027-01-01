module

public import Kahler.ChartLinked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Connected open balls for the chart-chain distance

Replace a chain of cost less than the radius by connected sets along
its edges. It suffices to control the distances to both endpoints of
each edge. The argument does not require a minimizing chain.
-/
@[expose] public section
namespace Kahler
open Set

namespace Chain
variable {X : Type*} [TopologicalSpace X] {w : X → X → ℝ → Prop}

/-- The two endpoint bounds allow the edge relation to be directed.
Reversing a chain merely exchanges these bounds. -/
theorem Linked.isConnected_ball (link : Linked w)
    (edge : ∀ x y r, 0 ≤ r → w x y r → ∃ K : Set X, x ∈ K ∧ y ∈ K ∧
      IsPreconnected K ∧ ∀ z ∈ K, distance w x z ≤ r ∧ distance w y z ≤ r)
    (x : X) {R : ℝ} (pos : 0 < R) : IsConnected {y | distance w x y < R} := by
  have join {a b : X} {r : ℝ} (p : Chain w a b r) :
      ∃ K : Set X, a ∈ K ∧ b ∈ K ∧ IsPreconnected K ∧
        ∀ z ∈ K, distance w a z ≤ r ∧ distance w b z ≤ r := by
    induction p with
    | refl a =>
      refine ⟨{a}, rfl, rfl, isPreconnected_singleton, ?_⟩
      rintro _ (rfl : _ = a)
      simp
    | edge hr e => exact edge _ _ _ hr e
    | reverse _ ih =>
      obtain ⟨K,ha,hb,c,small⟩ := ih
      exact ⟨K,hb,ha,c,fun z hz => (small z hz).symm⟩
    | @append a b c r s p q ih jh =>
      obtain ⟨K,ha,hb,ck,left⟩ := ih
      obtain ⟨L,hb',hc,cl,right⟩ := jh
      refine ⟨K ∪ L, Or.inl ha, Or.inr hc, IsPreconnected.union b hb hb' ck cl, ?_⟩
      rintro z (hz|hz)
      · obtain ⟨u,v⟩ := left z hz
        exact ⟨u.trans (le_add_of_nonneg_right q.nonneg),
          (triangle link c b z).trans ((add_le_add q.reverse.distance_le v).trans_eq (add_comm s r))⟩
      · obtain ⟨u,v⟩ := right z hz
        exact ⟨(triangle link a b z).trans (add_le_add p.distance_le u),
          v.trans (le_add_of_nonneg_left p.nonneg)⟩
  refine ⟨⟨x, (diag w x).trans_lt pos⟩, isPreconnected_of_forall x ?_⟩
  intro y hy
  obtain ⟨r,p,_,lt⟩ := (link.isGLB x y).exists_between hy
  obtain ⟨K,hx,hy,c,small⟩ := join p
  exact ⟨K,fun z hz => (small z hz).1.trans_lt lt,hx,hy,c⟩

end Chain

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)

/-- Every subsegment is an admissible edge with at most the original
cost, even when its orientation is reversed. -/
theorem step_subsegment {i : κ} {z v : ι → ℂ} {r : ℝ}
    (seg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • v ∈ (a.e i).source ∧
      (k.speed i (z + t • v) v)^2 ≤ r^2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    k.step (a.e i (z + s • v)) (a.e i (z + t • v)) r := by
  refine ⟨i,z + s • v,(t-s) • v,rfl,?_,fun u hu => ?_⟩
  · rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [smul_smul, add_assoc, ← add_smul]
  have mid : s + u * (t-s) ∈ Icc (0 : ℝ) 1 := by
    rw [show s + u * (t-s) = (1-u) • s + u • t by simp only [smul_eq_mul]; ring]
    exact convex_Icc _ _ hs ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  obtain ⟨src,cap⟩ := seg _ mid
  refine ⟨src,?_⟩
  have len : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩
  rw [← k.speed_sq src, speed_smul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (k.speed_nonneg _ _ _))
    (mul_le_of_le_one_left (k.speed_nonneg _ _ _) len) 2).trans cap

theorem isConnected_chartBall (link : Chain.Linked k.step) (x : X) {R : ℝ} (pos : 0 < R) :
    IsConnected {y | k.chartDistance x y < R} := by
  refine link.isConnected_ball ?_ x pos
  rintro _ _ r hr ⟨i,z,v,rfl,rfl,seg⟩
  let γ := fun t : ℝ => a.e i (z + t • v)
  have reg : ContinuousOn γ (Icc 0 1) :=
    (a.e i).continuousOn.comp (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn (fun t ht => (seg t ht).1)
  have sub {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      k.chartDistance (γ s) (γ t) ≤ r := by
    refine (Chain.edge hr (k.step_subsegment (i := i) (z := z) (v := v) ?_ hs ht)).distance_le
    intro u hu
    exact ⟨(seg u hu).1,(k.speed_sq (seg u hu).1 v).trans_le (seg u hu).2⟩
  have l : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨γ '' Icc 0 1, ⟨0,l,by simp [γ]⟩, ⟨1,h,by simp [γ]⟩, isPreconnected_Icc.image γ reg, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  simpa only [chartDistance,γ,zero_smul,add_zero,one_smul] using And.intro (sub l ht) (sub h ht)

theorem isConnected_chartBall_div (link : Chain.Linked k.step) (x : X)
    {s R : ℝ} (hs : 0 < s) (pos : 0 < R) :
    IsConnected {y | k.chartDistance x y / s < R} := by
  simp_rw [div_lt_iff₀ hs]
  exact k.isConnected_chartBall link x (mul_pos pos hs)

end ComplexCover.Potential
end Kahler
