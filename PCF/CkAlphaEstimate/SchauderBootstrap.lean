module

public import PCF.CkAlphaEstimate.LocalSystem
public import Kahler.Parabolic.SpatialDerivativeRegularity
import Kahler.SpatialTranslate
import Mathlib.Tactic.Linarith

/-! # Spatial Schauder bootstrap for Chen–Zheng, Proposition 5.37

The two linear interior estimates are kept explicit. The passage to
the limit of difference quotients is proved in Kahler.CZSpatialLimit.
All comparison constants are chosen before specifying the solution,
the start of the window, or the displacement.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial MatrixCalculus Metric Set Filter
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {n k : ℕ} {R : Range n} {U V : Set (Point n)} {I : Set ℝ} {m α K ρ : ℝ}
  {u p : ℝ → Scalar n} {v : Point n}

private theorem shifted_metrics (h : Classical R U I m u p) (d : Point n)
    (maps : ∀ x ∈ V, x + d ∈ U) :
    ContinuousOn (Function.uncurry fun t => metric (fun y => u t (y+d))) (I ×ˢ V) :=
  (continuous_shift h.coefficients d maps).congr (fun _ _ => hess_shift _ _ _ _ _)

private theorem small_displacements {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {a b : ℝ} (h : a < b) :
    ∀ᶠ ρ in 𝓝[≠] (0:ℝ), ρ ≠ 0 ∧ ∀ x ∈ ball (0:E) a, Fits (ball 0 b) x v ρ := by
  have d : Tendsto (fun ρ : ℝ => ρ • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul, id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))).smul_const v
  filter_upwards [eventually_mem_nhdsWithin, d.eventually (ball_mem_nhds _ (sub_pos.mpr h))]
    with ρ hn hr
  refine ⟨hn, fun x hx => Fits.of_convex (convex_ball _ _) (ball_subset_ball h.le hx) ?_⟩
  rw [dist_zero_right] at hr
  rw [mem_ball_zero_iff] at hx ⊢
  exact (norm_add_le _ _).trans_lt (by linarith only [hx,hr])

/-- One step of the iteration. Space for the pressure estimate, space
for the translated cylinder and space for the parabolic estimate are
reserved separately. -/
theorem gain (ell : Elliptic n α) (par : Parabolic n α) (ha : 0 < α)
    (R : Range n) (k : ℕ) (K D m r R₀ L ε : ℝ)
    (hr : 0 < r) (hR : r < R₀) (hL : 0 < L) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s T : ℝ, T - s ≤ L → ∀ u p : ℝ → Scalar n,
      Classical R (ball 0 R₀) (Ioo s T) m u p →
      (∀ t ∈ Ioo s T, ∀ x ∈ ball 0 R₀, |p t x| ≤ D) →
      (∀ t ∈ Ioo s T, Bound α (ball 0 R₀) K (k+2) (u t)) →
      ∀ t ∈ Ico (s+ε) T, Bound α (ball 0 r) C (k+3) (u t) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hR
  obtain ⟨a, ha', hab⟩ := exists_between hb
  obtain ⟨P, _, pressure⟩ := ell R k K D m b R₀ (hr.trans hb) hb'
  obtain ⟨C, hc, smooth⟩ := par R k K P r a L ε hr ha' hL he
  refine ⟨max K C, hc.trans (le_max_right _ _), ?_⟩
  intro s T hT u p flow hp hu t ht
  have hs : t ∈ Ioo s T := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  have sub : ball (0:Point n) a ⊆ ball 0 R₀ := ball_subset_ball (hab.trans hb').le
  have inside : ball (0:Point n) r ⊆ ball 0 R₀ := ball_subset_ball hR.le
  refine Bound.of_quotients isOpen_ball (convex_ball _ _) ha (hc.trans (le_max_right _ _))
    ((hu t hs).zero.mono inside (le_max_left _ _))
    (fun x hx => ((flow.slice t hs).reg x (inside hx)).differentiableAt (by norm_num)) ?_
  intro v hv
  filter_upwards [small_displacements v hab] with ρ hρ
  have fit (x) (hx : x ∈ ball (0:Point n) a) : Fits (ball 0 R₀) x v ρ :=
    fun z hz => ball_subset_ball hb'.le (hρ.2 x hx z hz)
  have maps (x) (hx : x ∈ ball (0:Point n) a) := (fit x hx).stop
  have range (j) (hj : j ∈ Ioo s T) :=
    And.intro ((flow.slice j hj).mono sub) ((flow.slice j hj).shift _ maps)
  refine Bound.mono (smooth s T hT u (fun j x => u j (x + ρ • v))
    (fun j => quotient (u j) v ρ) (fun j => quotient (p j) v ρ) range
    (fun j hj => ⟨(hu j hj).mono sub le_rfl, (hu j hj).shift _ maps⟩)
    (flow.coefficients.mono (prod_mono Subset.rfl sub)) (shifted_metrics flow _ maps)
    (fun j hj _ hx => average_bounds (range j hj).1 (range j hj).2 hx)
    (continuous_quotient flow.continuous sub maps) ?_
    (fun j hj => ((hu j hj).quotient_zero hv fit hρ.1).sup)
    (continuous_quotient flow.source sub maps) ?_
    (fun _ hj _ hx => flow.secant hj (sub hx) (maps _ hx)) t ht)
    Subset.rfl (le_max_right _ _)
  · intro j hj x hx
    exact contDiffAt_const.mul (((range j hj).2.reg x hx).sub ((range j hj).1.reg x hx))
  · intro j hj
    have h := pressure (u j) (p j) (flow.slice j hj) (hu j hj)
      (flow.pressure j hj) (hp j hj) (flow.poisson j hj)
    exact h.quotient_bound hv hρ.2 hρ.1

theorem Classical.restrict (h : Classical R U I m u p) {J : Set ℝ} (sub : V ⊆ U)
    (time : J ⊆ I) : Classical R V J m u p where
  slice t ht := (h.slice t (time ht)).mono sub
  pressure t ht x hx := h.pressure t (time ht) x (sub hx)
  continuous := h.continuous.mono (prod_mono time sub)
  coefficients := h.coefficients.mono (prod_mono time sub)
  source := h.source.mono (prod_mono time sub)
  poisson t ht x hx := h.poisson t (time ht) x (sub hx)
  time t ht := by
    obtain ⟨c, d⟩ := h.time t (time ht)
    exact ⟨c, fun x hx => d x (sub hx)⟩

/-- Waiting times at the successive stages are ε/2ᵏ, …, ε/4, ε/2.
Their sum is strictly less than ε for every finite order. -/
theorem bootstrap (ell : Elliptic n α) (par : Parabolic n α) (ha : 0 < α)
    (R : Range n) (K D m R₀ L : ℝ) (hL : 0 < L)
    (k : ℕ) (r ε : ℝ) (hr : 0 < r) (hR : r < R₀) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s T : ℝ, T - s ≤ L → ∀ u p : ℝ → Scalar n,
      Classical R (ball 0 R₀) (Ioo s T) m u p →
      (∀ t ∈ Ioo s T, ∀ x ∈ ball 0 R₀, |p t x| ≤ D) →
      (∀ t ∈ Ioo s T, Bound α (ball 0 R₀) K 2 (u t)) →
      ∀ t ∈ Ico (s+ε) T, Bound α (ball 0 r) C (k+2) (u t) := by
  induction k generalizing r ε with
  | zero =>
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    intro s T _ u p _ _ hu t ht
    exact (hu t ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩).mono
      (ball_subset_ball hR.le) (le_max_left _ _)
  | succ k ih =>
    obtain ⟨a, hra, haR⟩ := exists_between hR
    obtain ⟨M, _, first⟩ := ih a (ε/2) (hr.trans hra) haR (half_pos he)
    obtain ⟨C, hC, last⟩ := gain ell par ha R k M D m r a L (ε/2) hr hra hL (half_pos he)
    refine ⟨C, hC, ?_⟩
    intro s T hT u p flow hp hu t ht
    have sub : Ioo (s+ε/2) T ⊆ Ioo s T :=
      Ioo_subset_Ioo (le_add_of_nonneg_right (half_pos he).le) le_rfl
    have inside : ball (0:Point n) a ⊆ ball 0 R₀ := ball_subset_ball haR.le
    exact last (s+ε/2) T (by linarith) u p (flow.restrict inside sub)
      (fun j hj x hx => hp j (sub hj) x (inside hx))
      (fun j hj => first s T hT u p flow hp hu j (Ioo_subset_Ico_self hj)) t
      ⟨by linarith only [ht.1], ht.2⟩

open scoped ContDiff in
/-- Smoothness of every interior spatial slice in mathlib's Fréchet sense. -/
theorem Classical.spatial_smooth (ell : Elliptic n α) (par : Parabolic n α) (ha : 0 < α)
    {D r R₀ s T t : ℝ}
    (h : Classical R (ball 0 R₀) (Ioo s T) m u p)
    (hp : ∀ z ∈ Ioo s T, ∀ x ∈ ball 0 R₀, |p z x| ≤ D)
    (hu : ∀ z ∈ Ioo s T, Bound α (ball 0 R₀) K 2 (u z))
    (hr : 0 < r) (hR : r < R₀) (ht : t ∈ Ioo s T) :
    ContDiffOn ℝ ∞ (u t) (ball 0 r) := by
  refine contDiffOn_infty.mpr fun j => ?_
  obtain ⟨C, hc, b⟩ := bootstrap ell par ha R K D m R₀ (T-s) (sub_pos.mpr (ht.1.trans ht.2))
    j r (t-s) hr hR (sub_pos.mpr ht.1)
  have h' := b s T le_rfl u p h hp hu t ⟨by linarith, ht.2⟩
  exact (h'.contDiffOn isOpen_ball (convex_ball _ _) ha hc).of_le
    (by exact_mod_cast Nat.le_add_right j 2)

end PCF.ParabolicTheory.Higher
