module

public import Kahler.ChartSpeed
public import Kahler.LocalExtension
import Kahler.DirectionalMollify

/-! # Localizing continuous scalars before and after mollification

Enlarge a compact set in a chart before choosing a convolution radius.
After convolution, transport the derivative estimate by the differential
of the chart transition.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set Metric
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {i : κ} {S : Set X}

local notation "E" => ι → ℂ

theorem localize_continuous (hs : IsClosed S) (hi : S ⊆ (a.e i).target)
    {f : X → ℝ} (hf : Continuous f) :
    ∃ F : E → ℝ, Continuous F ∧ HasCompactSupport F ∧
      ∃ p : ℝ, 0 < p ∧ ∀ x ∈ (a.e i).symm '' S, ∀ y ∈ ball x p, F y = f (a.e i y) := by
  let e := a.e i
  obtain ⟨χ,_,supp,one⟩ := a.local_cutoff e.open_target hs hi
  let F := e.source.indicator ((χ.val * f) ∘ e)
  have sub : tsupport (χ.val * f) ⊆ e.target := tsupport_mul_subset_left.trans supp
  obtain ⟨hc,inc⟩ := Cutoff.in_coordinates e (HasCompactSupport.of_compactSpace _) sub
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,hc,?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · apply (((a.continuous_test4 χ).mul hf).continuousAt.comp (e.continuousAt hx)).congr
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact (indicator_of_mem hy _).symm
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc _) hx)).symm
  · have hk := hs.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hi)
    have inside : e.symm '' S ⊆ interior {y | F y = f (e y)} := by
      rintro _ ⟨x,hx,rfl⟩
      have hy := e.map_target (hi hx)
      have t : Tendsto e (𝓝 (e.symm x)) (𝓝 x) := by
        simpa only [e.right_inv (hi hx)] using (e.continuousAt hy).tendsto
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [e.open_source.mem_nhds hy,(one x hx).comp_tendsto t] with y hz h
      change χ.val (e y) = 1 at h
      simp only [F,indicator_of_mem hz,Function.comp_apply,Pi.mul_apply,h,one_mul]
    obtain ⟨p,hp,sub⟩ := hk.exists_thickening_subset_open isOpen_interior inside
    exact ⟨p,hp,fun x hx _ hy => interior_subset (sub (mem_thickening_iff.mpr ⟨x,hx,hy⟩))⟩

variable [DecidableEq ι] (k : a.Potential)

/-- Only the region on which the partition weight can be active matters. -/
theorem Potential.transfer_speed (hs : IsClosed S) (hi : S ⊆ (a.e i).target)
    {G : E → ℝ} (hg : ContDiff ℝ 2 G)
    (bound : ∀ y ∈ (a.e i).symm '' S, ∀ v, |fderiv ℝ G y v| ≤ 2 * k.speed i y v) :
    ∃ g : X → ℝ, a.Twice g ∧ ∀ x ∈ S, g x = G ((a.e i).symm x) ∧
      ∀ v, |fderiv ℝ (g ∘ a.e (a.index x)) (a.point x) v| ≤
        2 * k.speed (a.index x) (a.point x) v := by
  have reg : a.TwiceOn (a.e i).target (G ∘ (a.e i).symm) := by
    intro j y hy
    exact (hg.contDiffAt.comp y (((a.transition j i y hy.1 hy.2).restrict_scalars ℝ).of_le
      (by norm_num))).contDiffWithinAt
  obtain ⟨g,hg',germ⟩ := a.local_extension (a.e i).open_target hs hi reg
  refine ⟨g,hg',fun x hx => ⟨(germ x hx).eq_of_nhds,fun v => ?_⟩⟩
  have hy := a.point_mem x
  have mem : a.e (a.index x) (a.point x) ∈ (a.e i).target := by rw [a.point_eq x]; exact hi hx
  have t : Tendsto (a.e (a.index x)) (𝓝 (a.point x)) (𝓝 x) := by
    simpa only [point_eq] using ((a.e _).continuousAt hy).tendsto
  have eq : g ∘ a.e (a.index x) =ᶠ[𝓝 (a.point x)] G ∘ a.tr (a.index x) i :=
    (germ x hx).comp_tendsto t
  have d : DifferentiableAt ℝ (a.tr (a.index x) i) (a.point x) :=
    ((a.transition _ i _ hy mem).restrict_scalars ℝ).differentiableAt (by norm_num)
  rw [eq.fderiv_eq,fderiv_comp _ (hg.differentiable (by norm_num) _) d,
    ContinuousLinearMap.comp_apply,k.speed_transition hy mem]
  exact bound _ ⟨_,hx,congrArg (a.e i).symm (a.point_eq x).symm⟩ _


/-- Approximate a scalar with unit Lipschitz constant for chart edges
on a single compact set without a global ellipticity constant. -/
theorem Potential.approximate_in_chart (hs : IsClosed S) (hi : S ⊆ (a.e i).target)
    {f : X → ℝ} (hf : Continuous f)
    (lip : ∀ x y r, 0 ≤ r → k.step x y r → |f y - f x| ≤ r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → ℝ, a.Twice g ∧ ∀ x ∈ S, |g x - f x| ≤ ε ∧
      ∀ v, |fderiv ℝ (g ∘ a.e (a.index x)) (a.point x) v| ≤
        2 * k.speed (a.index x) (a.point x) v := by
  obtain ⟨F,cont,supp,q,hq,localEq⟩ := localize_continuous hs hi hf
  let K := (a.e i).symm '' S
  have hk : IsCompact K := hs.isCompact.image_of_continuousOn ((a.e i).continuousOn_symm.mono hi)
  have sub : K ⊆ (a.e i).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact (a.e i).map_target (hi hx)
  obtain ⟨p,hp,step⟩ := k.local_speed i hk sub
  have est (x) (hx : x ∈ K) (v : E) : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ ball x (min p (q/2)),
      |F (y + t • v) - F y| ≤ |t| * (2 * k.speed i x v) := by
    have small : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < q/2 :=
      (continuous_id.smul continuous_const).norm.continuousAt
        (gt_mem_nhds (by simpa using half_pos hq))
    filter_upwards [small,step x hx v] with t ht ht' y hy
    have hy' := (mem_ball.mp hy).trans_le (min_le_right _ _)
    have mem : y + t • v ∈ ball x q := by
      apply mem_ball.mpr
      refine (dist_triangle _ y _).trans_lt ?_
      rw [dist_self_add_left]
      exact (add_lt_add ht hy').trans_eq (add_halves _)
    rw [localEq x hx _ mem,localEq x hx y (mem_ball.mpr (hy'.trans (half_lt_self hq)))]
    exact lip _ _ _ (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (k.speed_nonneg _ _ _)))
      (ht' y (ball_subset_ball (min_le_left _ _) hy))
  obtain ⟨G,hG,near,grad⟩ := approximate_directional cont supp
    ⟨_,lt_min hp (half_pos hq),est⟩ he
  obtain ⟨g,hg,control⟩ := k.transfer_speed hs hi hG grad
  refine ⟨g,hg,fun x hx => ⟨?_,(control x hx).2⟩⟩
  have eq := localEq _ ⟨x,hx,rfl⟩ _ (mem_ball_self hq)
  rw [(a.e i).right_inv (hi hx)] at eq
  rw [(control x hx).1,← eq]
  exact near _

end Kahler.ComplexCover
