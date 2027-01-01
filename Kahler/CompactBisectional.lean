module

public import Kahler.FrameInChart
public import Kahler.CurvatureBound
public import Kahler.CurvaturePullback
public import Kahler.ForwardTrace
public import Kahler.EntryForm
public import Kahler.FormComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower bisectional curvature bounds on a fixed compact coordinate piece

Normal coordinates need no uniform bounds on higher derivatives. The
term quadratic in the second derivative of the coordinate change has
the favourable sign for a lower bound on the curvature.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Set ComplexCoordinates MatrixCalculus ComplexHessian Matrix
open scoped Matrix.Norms.Operator ComplexOrder Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℂ)} {L D : ℝ}

namespace ComplexCoordinates
variable {G H : (ι → ℂ) → Matrix ι ι ℂ}

/-- A common bound for the mixed second derivatives of all entries. -/
theorem compact_mixed (hc : IsCompact K) (hg : ∀ y ∈ K, ContDiffAt ℝ 2 G y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ K, ∀ i j p q, ‖gram X Y (fun w => G w i j) y p q‖ ≤ D := by
  let F (y : ι → ℂ) (v : ι × ι × ι × ι) :=
    gram X Y (fun w => G w v.1 v.2.1) y v.2.2.1 v.2.2.2
  have cf : ContinuousOn F K := continuousOn_pi.mpr fun v y hy =>
    (contDiff_metric X Y (contDiffAt_entries.mp (hg y hy) v.1 v.2.1) (m := 0)
      (by norm_num) v.2.2.1 v.2.2.2).continuousAt.continuousWithinAt
  obtain ⟨R, hr⟩ := hc.exists_bound_of_continuousOn cf
  exact ⟨max 0 R, le_max_left _ _, fun y hy i j p q =>
    (norm_le_pi_norm (F y) (i,j,p,q)).trans ((hr y hy).trans (le_max_right _ _))⟩

variable {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}

/-- Only the upper bound survives subtraction of the positive form. -/
theorem mixed_upper (hf : ContDiffAt ℂ 3 f z) (hg : ContDiffAt ℝ 2 G (f z))
    (hm : ∀ᶠ y in 𝓝 (f z), (G y).PosSemidef) (ha : IsUnit (jac f z).det)
    (he : H =ᶠ[𝓝 z] fun y => jac f y * G (f y) * (jac f y)ᴴ)
    (hl : (((L^2 : ℝ) : ℂ) • G (f z) - 1).PosSemidef) (h₀ : H z = 1)
    (hd : ∀ i j p q, ‖gram X Y (fun w => G w i j) (f z) p q‖ ≤ D)
    (k : ι) (hz : zMat X Y k H z = 0) (hb : barMat X Y k H z = 0) :
    (((((Fintype.card ι : ℝ)^2 * L^4 * D : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
      mixedMat X Y k H z).PosSemidef := by
  have hf₂ : ContDiffAt ℂ 2 f z := hf.of_le (by norm_num)
  have one : jac f z * G (f z) * (jac f z)ᴴ = 1 := he.self_of_nhds.symm.trans h₀
  have adj : (mixedMat X Y k (G ∘ f) z).IsHermitian := by
    have e : (fun y => ((G ∘ f) y)ᴴ) =ᶠ[𝓝 z] G ∘ f :=
      (hf.continuousAt.eventually hm).mono fun _ hy => hy.isHermitian.eq
    exact (mixedMat_adjoint X Y k (hg.comp z (hf₂.restrict_scalars ℝ))).symm.trans
      (mixedMat_congr X Y k e)
  have upper := entry_form_upper adj (mixed_entry_bound hf₂ hg hl one hd k)
  have hD := (norm_nonneg _).trans (hd k k k k)
  have comp := form_trans (by positivity) upper hl
  have form := comp.mul_mul_conjTranspose_same (jac f z)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, one] at form
  have eq : (Fintype.card ι : ℝ) * (Fintype.card ι * L^2 * D) * L^2 =
      (Fintype.card ι : ℝ)^2 * L^4 * D := by ring
  rw [eq] at form
  rw [mixed_congruence hf hg ha he k hz hb, sub_sub_eq_add_sub, add_sub_right_comm]
  exact form.add (hm.self_of_nhds.mul_mul_conjTranspose_same _)

end ComplexCoordinates

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i : κ} {y : ι → ℂ}

theorem bisectional_bound (hy : y ∈ (a.e i).source)
    (hl : (((L^2 : ℝ) : ℂ) • b.metric i y - 1).PosSemidef)
    (hd : ∀ j k p q, ‖gram X Y (fun w => b.metric i w j k) y p q‖ ≤ D) :
    (b.frame u (a.e i y)).curvatureLower ((Fintype.card ι : ℝ)^2 * L^4 * D) := by
  intro k
  let s := b.frame u (a.e i y)
  let f := b.fromNormal u (a.e i y) i
  have hx := (a.e i).map_source hy
  have he := b.fromNormal_metrics u hx
  have hf : f 0 = y := b.fromNormal_at u hy
  have hfg : s.g₀ =ᶠ[𝓝 0] fun z => jac f z * b.metric i (f z) * (jac f z)ᴴ :=
    he.mono fun _ hz => hz.2.2
  change (mixedMat s.X s.Y k s.inverseBase s.x + _).PosSemidef
  rw [s.mixed_inverseBase, neg_add_eq_sub]
  have hs : ContDiffAt ℂ 3 f 0 := (b.fromNormal_smooth u hx).of_le (by norm_num)
  exact mixed_upper hs (G := b.metric i)
    (by rw [hf]; exact contDiff_gram X Y (b.smooth_at hy) (by norm_num))
    (by
      rw [hf]
      filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
      exact (b.positive i z hz).posSemidef)
    he.self_of_nhds.1 hfg (by rw [hf]; exact hl) s.base (by rw [hf]; exact hd)
    k (s.z_base k) (s.bar_base k)

/-- Neither constant used here depends on the auxiliary potential. -/
theorem bisectional_compact (hc : IsCompact K) (hk : K ⊆ (a.e i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ C ≥ B, ∀ y ∈ K, ∀ u : a.Potential,
      (b.frame u (a.e i y)).curvatureLower C := by
  have hg : ∀ y ∈ K, ContDiffAt ℝ 2 (b.metric i) y := fun _ hy =>
    contDiff_gram X Y (b.smooth_at (hk hy)) (by norm_num)
  have cg : ContinuousOn (b.metric i) K := fun _ hy => (hg _ hy).continuousAt.continuousWithinAt
  obtain ⟨L, _, lower⟩ := CompactPatch.uniform_lower (hc.image_of_continuousOn cg) (by
    rintro _ ⟨y, hy, rfl⟩
    exact b.positive i y (hk hy))
  obtain ⟨D, hD, bound⟩ := compact_mixed hc hg
  refine ⟨(Fintype.card ι : ℝ)^2 * L^4 * D, by positivity, ?_⟩
  intro C h y hy u k
  have e := b.bisectional_bound u (hk hy) (lower _ (mem_image_of_mem _ hy)) (bound y hy) k
  rw [add_comm, ← sub_neg_eq_add] at e ⊢
  exact form_mono e PosSemidef.one h

end ComplexCover.Potential
end Kahler
