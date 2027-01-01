module

public import Kahler.Sobolev.SurfaceMollify
public import Kahler.LichnerowiczEnergy
import Kahler.HolderSpaces.JetFamilyComp
import Kahler.CoverPartition
import Kahler.CoverLog
import Mathlib.Tactic.Positivity

/-! # Approximation in the Laplacian graph norm with pointwise Hessian convergence

The normal frame is chosen independently at each point. The change
from a fixed mollification chart is differentiated twice at that point,
so no continuity of the chosen normal coordinates is assumed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Metric Set
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tendsto_second_comp {T : E → E} {z : E} {f : E → ℝ} {g : ℕ → E → ℝ}
    (d : ContDiffAt ℝ 2 T z) (hf : ContDiffAt ℝ 2 f (T z))
    (hg : ∀ n, ContDiffAt ℝ 2 (g n) (T z))
    (h₁ : Tendsto (fun n => fderiv ℝ (g n) (T z)) atTop (𝓝 (fderiv ℝ f (T z))))
    (h₂ : Tendsto (fun n => fderiv ℝ (fderiv ℝ (g n)) (T z)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) (T z)))) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (g n ∘ T)) z) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (f ∘ T)) z)) := by
  simp_rw [fun n => Little.second_comp (hg n) d, Little.second_comp hf d]
  let B := ContinuousLinearMap.compL ℝ E E ℝ
  let G (p : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) :=
    (B p.1).comp (fderiv ℝ (fderiv ℝ T) z) +
      (B.flip (fderiv ℝ T z)).comp (p.2.comp (fderiv ℝ T z))
  have c : Continuous G := (B.continuous.comp continuous_fst |>.clm_comp continuous_const).add
    (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const))
  let P (u : E → ℝ) := (fderiv ℝ u (T z),fderiv ℝ (fderiv ℝ u) (T z))
  change Tendsto (G ∘ fun n => P (g n)) atTop (𝓝 (G (P f)))
  have hr : Tendsto (fun n => P (g n)) atTop (𝓝 (P f)) := h₁.prodMk_nhds h₂
  exact (c.tendsto (P f)).comp hr

private theorem second_sum {J : Type*} [Fintype J] {f : J → E → ℝ} {z : E}
    (d : ∀ j, ContDiffAt ℝ 2 (f j) z) :
    fderiv ℝ (fderiv ℝ (∑ j, f j)) z = ∑ j, fderiv ℝ (fderiv ℝ (f j)) z := by
  have germ : fderiv ℝ (∑ j, f j) =ᶠ[𝓝 z] ∑ j, fderiv ℝ (f j) := by
    filter_upwards [eventually_all.mpr fun j => (d j).eventually (by simp)] with y h
    rw [fderiv_sum (fun j _ => (h j).differentiableAt (by norm_num)),Finset.sum_apply]
  exact germ.fderiv_eq.trans (fderiv_sum fun j _ =>
    ((d j).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

omit [NormedSpace ℝ E] in
private theorem second_sum_limit {J : Type*} [Fintype J] {u : ℕ → J → E} {v : J → E}
    (lim : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => ∑ i, u n i) atTop (𝓝 (∑ i, v i)) :=
  tendsto_finsetSum _ fun i _ => lim i

end

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
local notation "W" => (ι → ℂ)

def normalSecond (f : M → ℝ) (x : M) :=
  fderiv ℝ (fderiv ℝ (f ∘ b.param b x)) 0

omit [CompactSpace M] in
theorem normalSecond_sum {J : Type*} [Fintype J] {v : J → M → ℝ}
    (hv : ∀ j, a.Twice (v j)) (x : M) :
    b.normalSecond (∑ j, v j) x = ∑ j, b.normalSecond (v j) x := by
  have h (j : J) : ContDiffAt ℝ 2 (v j ∘ b.param b x) 0 :=
    (((hv j) (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
      (b.param_mem b x).self_of_nhds)).comp 0
        (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le (by norm_num))
  have e : (∑ j, v j) ∘ b.param b x = ∑ j, v j ∘ b.param b x := by
    funext z
    simp only [Finset.sum_apply,Function.comp_apply]
  unfold normalSecond
  rw [e]
  exact second_sum h

omit [CompactSpace M] in
private theorem normalSecond_congr {f g : M → ℝ} {x : M} (fg : f =ᶠ[𝓝 x] g) :
    b.normalSecond f x = b.normalSecond g x := by
  have q : Tendsto (b.param b x) (𝓝 0) (𝓝 x) := by
    simpa only [b.param_center] using (b.param_cont b x).tendsto
  exact (fg.comp_tendsto q).fderiv.fderiv_eq

omit [CompactSpace M] in
private theorem normalSecond_local {i : κ} {x : M} (hx : x ∈ (a.e i).target)
    {v : M → ℝ} {f : W → ℝ} (e : f =ᶠ[𝓝 ((a.e i).symm x)] v ∘ a.e i) :
    b.normalSecond v x = fderiv ℝ (fderiv ℝ (f ∘ (a.e i).symm ∘ b.param b x)) 0 := by
  have q : Tendsto (b.param b x) (𝓝 0) (𝓝 x) := by
    simpa only [b.param_center] using (b.param_cont b x).tendsto
  have r : v ∘ b.param b x =ᶠ[𝓝 0] f ∘ (a.e i).symm ∘ b.param b x := by
    filter_upwards [q.eventually ((a.e i).open_target.mem_nhds hx),
      (((a.e i).symm.continuousAt hx).tendsto.comp q).eventually e] with z hz he
    change f ((a.e i).symm (b.param b x z)) = _ at he
    simpa only [Function.comp_apply,(a.e i).right_inv hz] using he.symm
  exact r.fderiv.fderiv_eq

private theorem approximate_piece {i : κ} {v : M → ℝ} (hv : a.Twice v)
    (sub : tsupport v ⊆ (a.e i).target) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) :
    ∃ u : ℕ → a.Test4, (∀ n x, |(u n).val x - v x| ≤ ε n ∧
      |b.laplacian (u n).val x - b.laplacian v x| ≤ ε n) ∧
      ∀ x, Tendsto (fun n => b.normalSecond (u n).val x) atTop (𝓝 (b.normalSecond v x)) := by
  let e := a.e i
  let F := e.source.indicator (v ∘ e)
  obtain ⟨hc,hi⟩ := Cutoff.in_coordinates e (HasCompactSupport.of_compactSpace _) sub
  have germ (y : W) (hy : y ∈ e.source) : F =ᶠ[𝓝 y] v ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz using indicator_of_mem hz _
  have hf : ContDiff ℝ 2 F := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ e.source
    · exact ((hv i).contDiffAt (e.open_source.mem_nhds hy)).congr_of_eventuallyEq (germ y hy)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hi _) hy))
  choose G hg hk hs near using fun n => b.approximate_jet i hf hc hi (he n)
  let u (n : ℕ) : a.Test4 :=
    ⟨e.target.indicator (G n ∘ e.symm),a.contDiffOn_indicator le_rfl (hg n) (hk n) (hs n)⟩
  have eg (n : ℕ) (y : W) (hy : y ∈ e.source) : G n =ᶠ[𝓝 y] (u n).val ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp only [u,Function.comp_apply,indicator_of_mem (e.map_source hz),e.left_inv hz]
  have outside (x : M) (hx : x ∉ e.target) (n : ℕ) : (u n).val =ᶠ[𝓝 x] v := by
    have inc : tsupport (u n).val ⊆ e.target := (Cutoff.in_coordinates e.symm (hk n) (hs n)).2
    exact (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc _) hx)).trans
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub _) hx)).symm
  refine ⟨u,?_,?_⟩
  · intro n x
    by_cases hx : x ∈ e.target
    · have hy := e.map_target hx
      have val := (near n (e.symm x)).1
      have lap := (near n (e.symm x)).2.1
      rw [(eg n _ hy).eq_of_nhds,(germ _ hy).eq_of_nhds,Function.comp_apply,Function.comp_apply,
        e.right_inv hx] at val
      rw [b.localLap_eq (Test4.twice (u n)) hy (eg n _ hy),b.localLap_eq hv hy (germ _ hy),
        show a.e i (e.symm x) = x from e.right_inv hx] at lap
      exact ⟨val,lap⟩
    · rw [(outside x hx n).eq_of_nhds, b.laplacian_congr (outside x hx n)]
      simpa only [sub_self,abs_zero,and_self] using (he n).le
  · intro x
    by_cases hx : x ∈ e.target
    · let T := e.symm ∘ b.param b x
      have h : a.e (a.index x) ((b.coordinates b x).map 0) ∈ e.target := by
        rw [(b.coordinates b x).center,a.point_eq]
        exact hx
      have d : ContDiffAt ℝ 2 T 0 :=
        ((a.transition _ _ _ (b.param_mem b x).self_of_nhds h).of_le (by norm_num)
          |>.restrict_scalars ℝ).comp _ (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le
            (by norm_num))
      simp_rw [fun n => b.normalSecond_local hx (eg n _ (e.map_target hx)),
        b.normalSecond_local hx (germ _ (e.map_target hx))]
      apply tendsto_second_comp d hf.contDiffAt (fun n => (hg n).contDiffAt.of_le (by norm_num))
      · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
          (fun n => (near n _).2.2.1) lim)
      · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
          (fun n => (near n _).2.2.2) lim)
    · simpa only [fun n => b.normalSecond_congr (outside x hx n)] using
        (tendsto_const_nhds (x := b.normalSecond v x) (f := atTop (α := ℕ)))

variable [Fintype κ]

/-- In addition to uniform convergence of both graph components, the
full real Hessian in each fixed normal coordinate system converges. -/
theorem approximate_normalSecond {v : M → ℝ} (hv : a.Twice v)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (lim : Tendsto ε atTop (𝓝 0)) :
    ∃ u : ℕ → a.Test4, (∀ n x, |(u n).val x - v x| ≤ ε n ∧
      |b.laplacian (u n).val x - b.laplacian v x| ≤ ε n) ∧
      ∀ x, Tendsto (fun n => b.normalSecond (u n).val x) atTop (𝓝 (b.normalSecond v x)) := by
  let V (i : κ) := a.cutoffs.w i * v
  have reg (i : κ) : a.Twice (V i) := fun j => (a.cutoffs_test i j).mul (hv j)
  have supp (i : κ) : tsupport (V i) ⊆ (a.e i).target :=
    tsupport_mul_subset_left.trans (a.cutoffs.support i)
  have sum : ∑ i, V i = v := by
    funext x
    simp only [V, Finset.sum_apply, Pi.mul_apply, ← Finset.sum_mul, a.cutoffs.one, one_mul]
  let δ (n : ℕ) := ε n / (Fintype.card κ + 1)
  have hd (n : ℕ) : 0 < δ n := div_pos (he n) (by positivity)
  have dl : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using lim.div_const ((Fintype.card κ : ℝ) + 1)
  choose g near sec using fun i => b.approximate_piece (reg i) (supp i) hd dl
  let U (n : ℕ) (i : κ) := (g i n).val
  have u (n : ℕ) (i : κ) : a.Twice (U n i) := Test4.twice _
  have bound (n : ℕ) (p q : κ → ℝ) (h : ∀ i, |p i - q i| ≤ δ n) :
      |∑ i, p i - ∑ i, q i| ≤ ε n := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hd n).le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨fun n => ⟨∑ i, U n i, a.Test4.sum_mem fun i _ => (g i n).property⟩,?_,?_⟩
  · intro n x
    change |(∑ i, U n i) x - v x| ≤ ε n ∧ |b.laplacian (∑ i, U n i) x - b.laplacian v x| ≤ ε n
    rw [← sum,Finset.sum_apply,Finset.sum_apply,b.laplacian_sum _ (u n),b.laplacian_sum _ reg]
    exact ⟨bound n _ _ fun i => (near i n x).1,bound n _ _ fun i => (near i n x).2⟩
  · intro x
    change Tendsto (fun n => b.normalSecond (∑ i, U n i) x) atTop (𝓝 (b.normalSecond v x))
    rw [← sum,b.normalSecond_sum reg]
    simp_rw [fun n => b.normalSecond_sum (u n)]
    exact second_sum_limit (u := fun n i => b.normalSecond (U n i) x) (fun i => sec i x)

end ComplexCover.Potential
end Kahler
