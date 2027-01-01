module

public import LCMA.ProjectedDomain
public import LCMA.ConnectedRescaled
public import LCMA.BlockNeighborhood
public import Kahler.NestedDomains
import Kahler.InnerProjectionBall
import Kahler.BackgroundConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Projected domains at the heat scales

The comparison radius determines the inner radius. Only then choose
the middle radius, outer radius, scale ratio and initial time.
The sequence and chart are shared by all truncation indices.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover InverseCapacity Set MeasureTheory Metric

variable {m : ℕ} {κ X H : Type*} [MetricSpace X]
  {a : ComplexCover (Fin (m+1)) κ X} {i : κ}
local notation "Y" => (Fin m → ℂ)

theorem projected_start {z : Fin (m+1) → ℂ} {s : ℝ} (h : s ≤ 1) (src : closedBall z s ⊆ (a.e i).source)
    {x : X} (hx : x ∈ a.e i '' ball z s) :
    a.planeProjection i '' (a.e i '' ball z s) ⊆ ball (a.planeProjection i x) 3 := by
  have near (y : X) (hy : y ∈ a.e i '' ball z s) :
      dist (a.planeProjection i y) (planeSplit m z).1 < 1 := by
    obtain ⟨v,hv,rfl⟩ := hy
    refine lt_of_lt_of_le (mem_ball.mp ?_) h
    rw [← planeSplit_fst_image_ball]
    refine ⟨v,hv,?_⟩
    change (planeSplit m v).1 = (planeSplit m ((a.e i).symm (a.e i v))).1
    rw [(a.e i).left_inv (src (ball_subset_closedBall hv))]
  rintro _ ⟨y,hy,rfl⟩
  exact mem_ball.mpr ((dist_triangle_right _ _ (planeSplit m z).1).trans_lt
    (by linarith only [near x hx,near y hy]))

variable [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {b : a.Potential} {d : Family H X} {B : ℝ} {p : H → b.SameClass}
local notation "μ₀" => b.probability MeasureTheory.volume
local notation "D" => rescaled p

/-- The closed ball in each domain is retained for the terminal
estimate. The pole in the base is fixed throughout the construction. -/
def ProjectedNesting (b : a.Potential) (d : Family H X) (p : H → b.SameClass) (B : ℝ) : Prop :=
  ∃ α r C l k : ℝ, 0 < α ∧ α < 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < C ∧ 0 < l ∧ 0 < k ∧
    ∀ h, (∀ y, |d.F h y| ≤ B) → ∀ x : X,
      let t := fun j : ℕ => α^j * r
      let V := blockVolumes (b.probability MeasureTheory.volume) (rescaled p h) t x
      ∃ (q : Y) (Ω : ℕ → Set Y), Ω 0 = ball q 3 ∧
        (∀ j, closedBall q (l * (t j)^k) ⊆ Ω j) ∧
        NestedDomains Ω (fun j => C * V j / (t j)^(m+1))

theorem ProjectionSteps.nesting (steps : ProjectionSteps b d p B (D)) (hm : 0 < m)
    (hd : b.BackgroundDistance) (ref : RelativeReferences m)
    (ctl : SpatialControl d p (μ₀) B (D))
    (solve : ∀ h, ImplicitSolvableAt (p h)) : ProjectedNesting b d p B := by
  let := hd.connected
  obtain ⟨I,hi,heat⟩ := ctl.heat.scales
  obtain ⟨U,L,hU,hl,cut⟩ := steps
  obtain ⟨M,A,c,im,_,hc,make⟩ := cut I hi
  have mid := zero_lt_one.trans_le (hi.trans im.le)
  let R := max (8*M) A + 1
  have outer : 8*M < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have gap : A < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have big : 1 ≤ R := by linarith only [hi,im,outer]
  obtain ⟨C,T,τ,hC,ht,ti,hτ,charts⟩ := make R outer gap
  obtain ⟨S,g,P,hs,hg,hP,data⟩ := heat R big
  obtain ⟨α,ha,h1,link⟩ := comparison (X := X) hg hP
  obtain ⟨l,k,hlo,hk,back⟩ := ctl.comparison.background
  obtain ⟨u,w,hu,hw,proj⟩ := hd.inner_projection_ball hU
  let r := min S T
  have hr : 0 < r := lt_min hs ht
  have ri : r ≤ 1 := (min_le_right S T).trans ti
  let K := nestingConstant b L C τ c
  refine ⟨α,r,K,u * min l w,k,ha,h1,hr,ri,nestingConstant_pos hm hl hC hτ hc,
    by positivity,hk,?_⟩
  intro h hf x t V
  obtain ⟨i,z,s,_,s1,src,near,choose⟩ := charts x
  let π := a.planeProjection i
  let q := π x
  let F (j : ℕ) := {y | (D) h (t j) x y < R}
  have pos (j : ℕ) : 0 < t j := mul_pos (pow_pos ha j) hr
  have bound (j : ℕ) : t j ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ ha.le h1.le)
  have sets (j : ℕ) := choose h hf (t j) (pos j) ((bound j).trans (min_le_right _ _))
  have center : x ∈ F 0 := by
    change (D) h (t 0) x x < R
    rw [(ctl.comparison.metric h hf).diag _ (pos 0) ((bound 0).trans ri)]
    exact zero_lt_one.trans_le big
  have start : π '' F 0 ⊆ ball q 3 :=
    (image_mono (sets 0).1).trans (projected_start s1 src ((sets 0).1 center))
  have next (j : ℕ) (Ω : Set Y) (dom : Hyperconvex Ω) (inc : π '' F j ⊆ Ω) :
      ∃ W : Set Y, Hyperconvex W ∧ π '' F (j+1) ⊆ W ∧ closure W ⊆ Ω ∧
        RelativeBound Ω W (K * V j / (t j)^(m+1)) := by
    obtain ⟨sub,χ,step⟩ := sets j
    have coord : F j ⊆ (a.e i).target := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := sub hy
      exact (a.e i).map_source (src (ball_subset_closedBall hv))
    have top := (bound j).trans ri
    obtain ⟨v,implicit⟩ := solve h (t j) (pos j) top
    have conn := rescaled_connected (p := p) (h := h) (pos j) implicit x (zero_lt_one.trans_le hi)
    obtain ⟨W,hyper,contain,_,inside,cap⟩ := step.subdomain ref hm (pos j) hτ hc im mid
      outer gap (ctl.continuous h hf _ (pos j) top x) conn coord dom inc
    have ratio : t (j+1) ≤ α * t j := by
      dsimp only [t]
      rw [pow_succ',mul_assoc]
    have substep : F (j+1) ⊆ {y | (D) h (t j) x y < I} := fun y hy =>
      link _ _ _ _ (data h hf) _ (pos j) ((bound j).trans (min_le_left _ _))
        _ (pos (j+1)) ratio x y hy
    exact ⟨W,hyper,(image_mono substep).trans contain,inside,cap⟩
  obtain ⟨Ω,init,inc,nest⟩ := nested_domains (S := fun j => π '' F j)
    (cost := fun j => K * V j / (t j)^(m+1)) (hyperconvex_ball q (by norm_num : (0:ℝ) < 3))
    start next
  refine ⟨q,Ω,init,fun j => ?_,nest⟩
  have top := (bound j).trans ri
  have sp := Real.rpow_pos_of_pos (pos j) k
  have le : min l w * (t j)^k ≤ w := (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (pos j).le top hk.le)).trans (min_le_right _ _)
  rw [mul_assoc]
  refine (proj i x near _ (mul_pos (lt_min hlo hw) sp) le).trans
    ((image_mono ?_).trans (inc j))
  intro y hy
  exact lt_of_lt_of_le (back h hf _ (pos j) top x y (by
    rw [dist_comm]
    exact (mem_ball.mp hy).le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) sp.le))) big

end LCMA
