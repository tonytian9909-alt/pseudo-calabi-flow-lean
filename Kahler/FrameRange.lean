module

public import Kahler.CoverLengthTrace
public import Kahler.CoverComparison
public import Kahler.FormComparison

/-! # From normal-frame eigenvalues to a fixed coordinate range

The supremum includes the forward and reciprocal eigenvalues. We only
use continuity of traces to bound this set, with no continuity of the
normalizing frames. On compact chart pieces the final matrix bounds
use one constant for the reference metric and the prescribed bound for
relative ellipticity. They apply to arbitrary pairs of Kähler metrics.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix Set MatrixCalculus ComplexCoordinates ComplexHessian
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

namespace MatrixCalculus

/-- A compact set of positive Hermitian forms is uniformly comparable to
the identity. The set may be empty. The same constant is used both ways. -/
theorem compact_identity_comparison {K : Set (Matrix ι ι ℂ)} (hc : IsCompact K)
    (pos : ∀ G ∈ K, G.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ G ∈ K,
      ((C : ℂ) • (1 : Matrix ι ι ℂ) - G).PosSemidef ∧ ((C : ℂ) • G - 1).PosSemidef := by
  have one := continuousOn_const (s := K) (c := (1 : Matrix ι ι ℂ))
  obtain ⟨A,_,hA⟩ := compact_form_bounds hc one continuousOn_id
    (fun _ _ => PosDef.one) (fun _ h => (pos _ h).isHermitian)
  obtain ⟨B,_,hB⟩ := compact_form_bounds hc continuousOn_id one pos (fun _ _ => isHermitian_one)
  let C := max 1 (max A B)
  have le : max A B ≤ C := le_max_right _ _
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),fun G h => ?_⟩
  exact ⟨(hA _ ((le_max_left _ _).trans le) G h).2,
    (hB _ ((le_max_right _ _).trans le) G h).2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem descaled_form {G H : Matrix ι ι ℂ} {C : ℝ} (hc : 0 < C)
    (h : ((C : ℂ) • G - H).PosSemidef) :
    (G - ((C⁻¹ : ℝ) : ℂ) • H).PosSemidef := by
  have hi : 0 < ((C⁻¹ : ℝ) : ℂ) := Complex.pos_iff.mpr ⟨inv_pos.mpr hc,rfl⟩
  have e := h.smul hi.le
  rwa [smul_sub,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',
    Complex.ofReal_one,one_smul] at e

end MatrixCalculus

namespace ComplexCover.Potential
variable (b u : a.Potential) {D : ℝ}

/-- Symmetric ellipticity bound relative to a reference metric. -/
def ellipticity : ℝ :=
  ⨆ p : M × ι, max ((b.frame u p.1).a p.2) (((b.frame u p.1).a p.2)⁻¹)

theorem ellipticity_le [Nonempty M] (hn : 0 < Fintype.card ι)
    (cap : ∀ x i, (b.frame u x).a i ≤ D ∧ ((b.frame u x).a i)⁻¹ ≤ D) :
    b.ellipticity u ≤ D := by
  let : Nonempty ι := Fintype.card_pos_iff.mp hn
  exact ciSup_le fun p => max_le (cap p.1 p.2).1 (cap p.1 p.2).2

/-- Traces in opposite directions supply an a priori finite bound. -/
theorem frame_le_ellipticity [CompactSpace M] (x : M) (j : ι) :
    (b.frame u x).a j ≤ b.ellipticity u ∧ ((b.frame u x).a j)⁻¹ ≤ b.ellipticity u := by
  obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image
    ((u.continuous_trace_frame b).sup (b.continuous_trace_frame u)).continuousOn
  refine max_le_iff.mp (le_ciSup (f := fun p : M × ι =>
    max ((b.frame u p.1).a p.2) (((b.frame u p.1).a p.2)⁻¹)) ?_ (x,j))
  refine ⟨R, ?_⟩
  rintro _ ⟨⟨y,i⟩,rfl⟩
  refine le_trans ?_ (hR (mem_image_of_mem _ (mem_univ y)))
  change max _ _ ≤ max (Wedge.trace (u.frame b y).w) (Wedge.trace (b.frame u y).w)
  rw [u.frame_trace_swap b y]
  exact max_le_max
    (Finset.single_le_sum (f := (b.frame u y).a) (fun k _ => ((b.frame u y).pos k).le)
      (Finset.mem_univ i))
    (Finset.single_le_sum (f := (b.frame u y).w) (fun k _ => (inv_pos.mpr ((b.frame u y).pos k)).le)
      (Finset.mem_univ i))

theorem ellipticity_le_iff [CompactSpace M] [Nonempty M] (hn : 0 < Fintype.card ι) :
    b.ellipticity u ≤ D ↔ ∀ x i, (b.frame u x).a i ≤ D ∧ ((b.frame u x).a i)⁻¹ ≤ D := by
  refine ⟨fun h x i => ?_,b.ellipticity_le u hn⟩
  obtain ⟨f,r⟩ := b.frame_le_ellipticity u x i
  exact ⟨f.trans h,r.trans h⟩

/-- One common congruence transfers both bounds with no loss. -/
theorem frame_comparison {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (cap : ∀ j, (b.frame u (a.e i y)).a j ≤ D ∧ ((b.frame u (a.e i y)).a j)⁻¹ ≤ D) :
    ((D : ℂ) • b.metric i y - u.metric i y).PosSemidef ∧
    ((D : ℂ) • u.metric i y - b.metric i y).PosSemidef := by
  obtain ⟨hu,hb⟩ := b.fromNormal_center_metrics u hy
  have unit := (b.fromNormal_metrics u ((a.e i).map_source hy)).self_of_nhds.1
  constructor <;>
    apply ((isUnit_iff_isUnit_det _).mpr unit).posSemidef_star_right_conjugate_iff.mp <;>
    rw [star_eq_conjTranspose,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,← hu,hb,
      weights, ← diagonal_one, ← diagonal_smul, diagonal_sub] <;>
    refine PosSemidef.diagonal fun j => ?_
  · rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
    exact Complex.real_le_real.mpr (cap j).1
  · rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, Complex.real_le_real]
    exact (inv_le_iff_one_le_mul₀ ((b.frame u (a.e i y)).pos j)).mp (cap j).2

/-- The intrinsic constant is the least one simultaneously comparing
both coordinate forms, including in charts other than the selected one. -/
theorem ellipticity_le_iff_forms [CompactSpace M] [Nonempty M] (hn : 0 < Fintype.card ι) :
    b.ellipticity u ≤ D ↔ ∀ i y, y ∈ (a.e i).source →
      ((D : ℂ) • b.metric i y - u.metric i y).PosSemidef ∧
      ((D : ℂ) • u.metric i y - b.metric i y).PosSemidef := by
  rw [b.ellipticity_le_iff u hn]
  refine ⟨fun h _ _ hy => b.frame_comparison u hy (h _), fun h x j => ?_⟩
  obtain ⟨hu,hb⟩ := b.fromNormal_center_metrics u (a.point_mem x)
  let T := jac (b.fromNormal u (a.e (a.index x) (a.point x)) (a.index x)) 0
  obtain ⟨up,low⟩ := h _ _ (a.point_mem x)
  have upper := up.mul_mul_conjTranspose_same T
  have lower := low.mul_mul_conjTranspose_same T
  dsimp only [T] at upper lower
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hu, hb, a.point_eq] at upper lower
  have h₁ := (Complex.nonneg_iff.mp (upper.diag_nonneg (i := j))).1
  have h₂ := (Complex.nonneg_iff.mp (lower.diag_nonneg (i := j))).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, weights, diagonal_apply_eq, one_apply_eq,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, sub_nonneg] at h₁ h₂
  exact ⟨h₁,(inv_le_iff_one_le_mul₀ ((b.frame u x).pos j)).mpr h₂⟩

theorem one_le_ellipticity [CompactSpace M] [Nonempty M] (hn : 0 < Fintype.card ι) :
    1 ≤ b.ellipticity u := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨f,r⟩ := b.frame_le_ellipticity u x i
  rcases le_total 1 ((b.frame u x).a i) with h | h
  · exact h.trans f
  · exact ((one_le_inv₀ ((b.frame u x).pos i)).mpr h).trans r

theorem ellipticity_self [CompactSpace M] [Nonempty M] (hn : 0 < Fintype.card ι) :
    b.ellipticity b = 1 := by
  refine le_antisymm ((b.ellipticity_le_iff_forms b hn).mpr fun _ _ _ => ?_)
    (b.one_le_ellipticity b hn)
  simp [PosSemidef.zero]

theorem ellipticity_symm [CompactSpace M] [Nonempty M] (hn : 0 < Fintype.card ι) :
    b.ellipticity u = u.ellipticity b := by
  refine le_antisymm ?_ ?_ <;>
    rw [ellipticity_le_iff_forms _ _ hn] <;>
    intro i y hy
  · exact ((u.ellipticity_le_iff_forms b hn).mp le_rfl i y hy).symm
  · exact ((b.ellipticity_le_iff_forms u hn).mp le_rfl i y hy).symm

/-- Choose the cost of the reference metric before the ellipticity
bound, the moving metric, and the point. -/
theorem uniform_ellipticity_range [CompactSpace M] [Finite κ]
    (K : κ → Set (ι → ℂ)) (compact : ∀ i, IsCompact (K i))
    (sub : ∀ i, K i ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, ∀ u : a.Potential, b.ellipticity u ≤ D →
      ∀ i y, y ∈ K i →
      (u.metric i y - (((C * max 1 D)⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      ((((C * max 1 D) : ℝ) : ℂ) • 1 - u.metric i y).PosSemidef := by
  let S := ⋃ i, b.metric i '' K i
  have hc : IsCompact S := isCompact_iUnion fun i =>
    (compact i).image_of_continuousOn (fun _ h =>
      (contDiff_gram X Y (b.smooth_at (sub i h)) (m := 2)
        (by norm_num)).continuousAt.continuousWithinAt)
  have pos : ∀ G ∈ S, G.PosDef := by
    intro G hg
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hg
    exact b.positive i y (sub i hy)
  obtain ⟨C,hC,base⟩ := compact_identity_comparison hc pos
  refine ⟨C,hC,fun D g hg i y hy => ?_⟩
  let E := max 1 D
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hi,lo⟩ := base _ (mem_iUnion.mpr ⟨i,y,hy,rfl⟩)
  have cap : b.ellipticity g ≤ E := hg.trans (le_max_right _ _)
  obtain ⟨ub,lb⟩ := b.frame_comparison g (sub i hy) (D := E) (fun j => by
    obtain ⟨d,e⟩ := b.frame_le_ellipticity g (a.e i y) j
    exact ⟨d.trans cap,e.trans cap⟩)
  have up := form_trans hE.le ub hi
  rw [mul_comm E C] at up
  exact ⟨descaled_form (mul_pos hC hE) (form_trans hC.le lo lb), up⟩

/-- Uniform coordinate bounds on arbitrary finite families of compact
subsets. If the reference comparison costs C, the moving metric costs
C times max(1,D), independent of its derivatives and the selected point. -/
theorem ellipticity_range [CompactSpace M] [Finite κ]
    (K : κ → Set (ι → ℂ)) (compact : ∀ i, IsCompact (K i))
    (sub : ∀ i, K i ⊆ (a.e i).source) (D : ℝ) :
    ∃ lo hi : Matrix ι ι ℂ, lo.PosDef ∧ hi.PosDef ∧
      ∀ u : a.Potential, b.ellipticity u ≤ D → ∀ i y, y ∈ K i →
        (u.metric i y - lo).PosSemidef ∧ (hi - u.metric i y).PosSemidef := by
  obtain ⟨C,hC,range⟩ := b.uniform_ellipticity_range K compact sub
  have h : 0 < C * max 1 D := mul_pos hC (zero_lt_one.trans_le (le_max_left _ _))
  exact ⟨_,_,PosDef.one.smul (Complex.pos_iff.mpr ⟨inv_pos.mpr h,rfl⟩),
    PosDef.one.smul (Complex.pos_iff.mpr ⟨h,rfl⟩),range D⟩

end ComplexCover.Potential
end Kahler
