module

public import Kahler.Pluripotential.DecreasingProduct
public import Kahler.UpperCircleTrace
import Kahler.CoverShift
import Kahler.GramLinear
import Kahler.DiscTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Monotone regularization of bounded relative PSH potentials

A compact background with a positive-slope Monge–Ampère solver admits
smooth decreasing regularizations. Continuous majorants need not be PSH.
We compare their penalized envelopes to the original upper semicontinuous
function at a minimum and shift the approximants to order them.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover Filter Set Metric
open scoped ContDiff Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {u : X → ℝ}

/-- The upper-test description is meaningful for discontinuous functions.
It tests the Levi form of every smooth local upper support. -/
structure BoundedRelativePSH (b : a.Potential) (u : X → ℝ) : Prop where
  bounded : ∃ C : ℝ, ∀ x, |u x| ≤ C
  usc : UpperSemicontinuous u
  positive : a.UpperTest b.metric u

namespace BoundedRelativePSH

open InnerProductSpace ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

/-- A classical local criterion. Add the primitive in each chart and
compare with harmonic majorants on affine complex discs. Only the
inequality at the centre of each disc is needed. -/
theorem of_disc_comparison (bound : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (usc : UpperSemicontinuous u)
    (cmp : ∀ i, let U := b.v i + u ∘ a.e i
      ∀ (x v : ι → ℂ), v ≠ 0 → ∀ r : ℝ, 0 < r →
        (∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ (a.e i).source) →
        ∀ H : ℂ → ℝ, ContinuousOn H (closedBall 0 r) → HarmonicOnNhd H (ball 0 r) →
          (∀ z ∈ sphere 0 r, U (x + z • v) ≤ H z) → U x ≤ H 0) :
    BoundedRelativePSH b u := by
  refine ⟨bound,usc,fun i x hx g hg val dom => ?_⟩
  let U := b.v i + u ∘ a.e i
  have d := ((b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hx)).of_le
    (show (2 : WithTop ℕ∞) ≤ 4 by decide)
  have add : complexify (b.v i + g) = complexify (b.v i) + complexify g :=
    funext fun _ => Complex.ofReal_add _ _
  have sum := gram_add ComplexCoordinates.X Y (contDiff_ofReal d) (contDiff_ofReal hg)
  rw [← add] at sum
  change (gram ComplexCoordinates.X Y (complexify (b.v i)) x + gram ComplexCoordinates.X Y (complexify g) x).PosSemidef
  rw [← sum]
  apply (gram_posSemidef_iff_line (d.add hg)).mpr
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let line (z : ℂ) := x + z • v
  have atCentre : line 0 = x := by simp [line]
  have sm : ContDiffAt ℝ 2 line 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have near : Tendsto line (𝓝 0) (𝓝 x) := atCentre ▸ sm.continuousAt
  apply disc_test_nonneg (u := U ∘ line) (f := (b.v i + g) ∘ line)
    ((show ContDiffAt ℝ 2 (b.v i + g) (line 0) by rw [atCentre]; exact d.add hg).comp 0 sm)
    (by simp only [U,Function.comp_apply,atCentre,Pi.add_apply,val])
    (near.eventually (dom.mono fun _ le => add_le_add le_rfl le))
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (near ((a.e i).open_source.mem_nhds hx))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with r hr small H ch harm edge
  rw [Function.comp_apply,atCentre]
  exact cmp i x v hv r hr (fun _ hz => sub (closedBall_subset_closedBall (le_of_lt small) hz))
    H ch harm edge

/-- A decreasing limit satisfies the same upper-test criterion. On
a compact circle the strict comparison with H + ε holds for a single
approximant, even though convergence on the circle need not be uniform. -/
theorem of_decreasing {v : ℕ → a.Potential} {φ : ℕ → X → ℝ}
    (bound : ∃ C : ℝ, ∀ x, |u x| ≤ C) (seq : b.DecreasesTo u v φ) :
    BoundedRelativePSH b u := by
  have low (j : ℕ) (x : X) : u x ≤ φ j x :=
    le_of_tendsto (seq.pointwise x) ((eventually_ge_atTop j).mono fun _ hj => seq.antitone hj x)
  have usc : UpperSemicontinuous u := by
    intro x c hc
    obtain ⟨j,hj⟩ := ((seq.pointwise x).eventually (gt_mem_nhds hc)).exists
    filter_upwards [(a.continuous_test (seq.represents j).twice).continuousAt.eventually
      (gt_mem_nhds hj)] with z hz
    exact (low j z).trans_lt hz
  apply of_disc_comparison bound usc
  intro i U x y hy r hr inside H ch harm edge
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := sphere (0:ℂ) r
  let line (z : ℂ) := x + z • y
  let F (j : ℕ) := b.v i + φ j ∘ a.e i
  let G (j : ℕ) := {z : S | F j (line z) < H z + ε}
  have cp : IsCompact (univ : Set S) := by
    let := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) r)
    exact isCompact_univ
  have op (j : ℕ) : IsOpen (G j) := by
    have C : ContinuousOn (F j ∘ line) S :=
      ((seq.represents j).continuousPSH i).cont.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        (fun _ hz => inside _ (sphere_subset_closedBall hz))
    exact isOpen_lt (continuousOn_iff_continuous_domRestrict.mp C)
      ((continuousOn_iff_continuous_domRestrict.mp (ch.mono sphere_subset_closedBall)).add continuous_const)
  have cover : (univ : Set S) ⊆ ⋃ j, G j := by
    intro z _
    have conv := (seq.pointwise (a.e i (line z))).const_add (b.v i (line z))
    have lt : b.v i (line z) + u (a.e i (line z)) < H z + ε :=
      (edge z z.property).trans_lt (lt_add_of_pos_right _ hε)
    exact mem_iUnion.mpr (conv.eventually (gt_mem_nhds lt)).exists
  have inc : Monotone G := by
    intro j k jk z hz
    exact lt_of_le_of_lt (add_le_add le_rfl (seq.antitone jk (a.e i (line z)))) hz
  obtain ⟨j,sub⟩ := cp.elim_directed_cover G op cover inc.directed_le
  have cmp := ((seq.represents j).continuousPSH i).compare x y hy r hr inside
    (fun z => H z + ε) (ch.add continuousOn_const) (harm.add (harmonicOnNhd_const _))
    (fun z hz => (show F j (line z) < H z + ε from sub (mem_univ (⟨z,hz⟩ : S))).le)
    0 (mem_ball_self hr)
  rw [zero_smul,add_zero] at cmp
  exact (add_le_add le_rfl (low j (a.e i x))).trans cmp

variable [CompactSpace X]

/-- At a minimum of the gap only upper semicontinuity of the competitor
is needed. Leave a positive fraction t of the background form. -/
private theorem penalty (h : BoundedRelativePSH b u) {v : a.Potential}
    {φ f : X → ℝ} {β t d : ℝ} (rep : b.Represents v φ) (hβ : 0 < β)
    (eq : ∀ x, b.ratio v x = β * (φ x - f x)) (ht : 0 < t) (lt : t < 1)
    (bound : ∀ x, (1-t) * u x ≤ f x + d) (x : X) :
    (1-t) * u x + Real.log (t ^ Fintype.card ι) / β - d ≤ φ x := by
  have scaled : UpperSemicontinuous (fun z => (1-t)*u z) := by
    intro z r hr
    have p := sub_pos.mpr lt
    filter_upwards [h.usc z (r/(1-t)) ((lt_div_iff₀' p).mpr hr)] with y hy
    exact (lt_div_iff₀' p).mp hy
  have lsc : LowerSemicontinuous (fun z => φ z - (1-t)*u z) := by
    simpa only [sub_eq_add_neg,Pi.neg_apply] using
      (a.continuous_test rep.twice).lowerSemicontinuous.add scaled.neg
  obtain ⟨z,_,hm⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨x,mem_univ _⟩
    isCompact_univ (lowerSemicontinuousOn_univ_iff.mpr lsc)
  have low := b.metric_lower_at_penalty_min h.positive rep lt (a.point_mem z)
    (by rw [point_eq]; exact hm.isLocalMin (by simp))
  have price := b.log_le_ratio_of_metric_lower ht (a.point_mem z) low
  rw [point_eq,eq,mul_comm] at price
  have inc : φ z - (1-t) * u z ≤ φ x - (1-t) * u x := hm (mem_univ x)
  linarith only [inc,bound z,(div_le_iff₀ hβ).mpr price]

/-- The envelope defined using continuous competitors dominates every
bounded upper semicontinuous PSH minorant. -/
theorem le_envelope (h : BoundedRelativePSH b u) (solve : b.AffineMA)
    {f : X → ℝ} (cf : Continuous f) (sub : u ≤ f) : u ≤ b.envelope f := by
  intro x
  by_contra! bad
  let δ := (u x - b.envelope f x)/6
  have hd : 0 < δ := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨C,cap⟩ := h.bounded
  obtain ⟨t,ht,small⟩ := exists_pos_mul_lt hd (max C δ)
  have lt : t < 1 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right C δ) ht.le).trans_lt small
  have tiny (y : X) : |t * u y| ≤ δ := by
    rw [abs_mul,abs_of_pos ht,mul_comm]
    exact (mul_le_mul_of_nonneg_right ((cap y).trans (le_max_left _ _)) ht.le).trans small.le
  let L := -Real.log (t ^ Fintype.card ι)
  obtain ⟨g,β,v,φ,large,_,_,rep,eq,near,osc⟩ :=
    solve.approximate_envelope cf hd (max 0 (L/δ))
  obtain ⟨hb,price⟩ := max_lt_iff.mp large
  have cost : -Real.log (t ^ Fintype.card ι) / β < δ :=
    (div_lt_iff₀ hb).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp price)
  have bound (y : X) : (1-t) * u y ≤ g y + 2*δ := by
    linarith only [sub y,(abs_le.mp (tiny y)).1,(abs_lt.mp (near y)).1]
  have low := h.penalty rep hb eq ht lt bound x
  rw [neg_div] at cost
  have close : u x < b.envelope f x + 5*δ := by
    linarith only [low,cost,(abs_le.mp (tiny x)).2,(abs_lt.mp (osc x)).2]
  unfold δ at *
  linarith only [bad,close]

variable [Nonempty X]

omit [CompactSpace X] in
/-- Taking running minima makes the continuous majorants decreasing. -/
private theorem obstacles (h : BoundedRelativePSH b u) :
    ∃ F : ℕ → X → ℝ, (∀ j, Continuous (F j)) ∧ Antitone F ∧
      (∀ j, u ≤ F j) ∧ ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (u x)) := by
  obtain ⟨C,cap⟩ := h.bounded
  obtain ⟨f,cf,bd,lim⟩ := continuous_majorants univ_nonempty
    (upperSemicontinuousOn_univ_iff.mpr h.usc) (fun x _ => cap x)
  let F : ℕ → X → ℝ := Nat.rec (motive := fun _ => X → ℝ) (f 0)
    (fun j prev x => min (prev x) (f (j+1) x))
  have reg (j) : Continuous (F j) ∧ u ≤ F j ∧ F j ≤ f j := by
    induction j with
    | zero => exact ⟨cf 0,fun x => (bd 0 x (mem_univ _)).1,le_rfl⟩
    | succ j ih =>
      exact ⟨ih.1.min (cf _),fun x => le_min (ih.2.1 x) (bd _ x (mem_univ _)).1,
        fun x => min_le_right _ _⟩
  exact ⟨F,fun j => (reg j).1,antitone_nat_of_succ_le fun _ _ => min_le_left _ _,
    fun j => (reg j).2.1,fun x => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (lim x (mem_univ _)) (fun j => (reg j).2.1 x)
      (fun j => (reg j).2.2 x)⟩

/-- A bounded PSH potential admits a sequence of smooth strictly
positive representatives decreasing pointwise, with no continuity
hypothesis on the limit and no uniform ellipticity of the sequence. -/
theorem regularize (h : BoundedRelativePSH b u) (solve : b.AffineMA) (hb : b.Smooth) :
    ∃ v φ, b.DecreasesTo u v φ := by
  obtain ⟨F,cf,anti,major,lim⟩ := h.obstacles
  let δ (j : ℕ) := (1/2:ℝ)^j
  have pos (j) : 0 < δ j := pow_pos (by norm_num) j
  have zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have dec (j) : b.envelope (F (j+1)) ≤ b.envelope (F j) := by
    obtain ⟨⟨p,le⟩,_⟩ := solve.envelope_greatest (cf (j+1))
    exact p.le_envelope (le.trans (anti (Nat.le_succ j)))
  choose g β v φ _ _ smooth rep _ _ near using
    fun j => solve.approximate_envelope (cf j) (pos j) 0
  let w (j : ℕ) := (v j).shift (-(3*δ j))
  let f (j : ℕ) (x : X) := φ j x + 3*δ j
  have lower (j x) : b.envelope (F j) x + 2*δ j ≤ f j x := by
    unfold f
    linarith only [(abs_lt.mp (near j x)).1]
  have upper (j x) : f j x ≤ b.envelope (F j) x + 4*δ j := by
    unfold f
    linarith only [(abs_lt.mp (near j x)).2]
  refine ⟨w,f,fun j => ?_,fun j i => ?_,antitone_nat_of_succ_le fun j x => ?_,fun x => ?_⟩
  · simpa only [w,f,sub_neg_eq_add] using (rep j).shift (-(3*δ j))
  · exact (hb.of_represents (rep j) (smooth j) i).sub contDiffOn_const
  · exact (upper (j+1) x).trans ((add_le_add (dec j x)
      (by unfold δ; rw [pow_succ]; linarith : 4*δ (j+1) ≤ 2*δ j)).trans (lower j x))
  · have top := (lim x).add (zero.const_mul 4)
    rw [mul_zero,add_zero] at top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun j => ((h.le_envelope solve (cf j) (major j) x).trans
        (le_add_of_nonneg_right (mul_nonneg zero_le_two (pos j).le))).trans (lower j x))
      (fun j => (upper j x).trans (add_le_add (b.envelope_le (cf j) x) le_rfl))

end BoundedRelativePSH
end LCMA
