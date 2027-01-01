module

public import Kahler.LeviMeasure
public import Kahler.Pluripotential.WeakLeviMollify
public import Kahler.LeviTrace
import Kahler.CircleBall
import Kahler.HolomorphicMollify
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Essential local upper bounds for plurisubharmonic distributions

Average the boundary values of smooth line restrictions over the whole
ball. Rotations preserve Haar measure, so this average is constant.
The maximum principle extends to this average by uniform closure.
Mollification then gives the same local upper bound almost everywhere.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

private theorem translate_laplacian_complex (g : ℂ → ℝ) (z : ℂ) :
    Δ (fun w => g (z+w)) 0 = Δ g z := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left, add_zero]

/-- The maximum principle at the center, proved with a strict quadratic barrier. -/
theorem disc_center_le_of_laplacian_nonneg {g : ℂ → ℝ} (reg : ContDiff ℝ 2 g)
    (lap : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Δ g z) {c : ℝ}
    (edge : ∀ z ∈ sphere (0 : ℂ) 1, g z ≤ c) : g 0 ≤ c := by
  by_contra! gap
  obtain ⟨ε,he,small⟩ := exists_between (sub_pos.mpr gap)
  let q : ℂ → ℝ := fun z => ‖z‖ ^ 2
  let f := (-ε) • q - g
  have sq : ContDiff ℝ 2 q := contDiff_id.norm_sq ℂ
  have sm : ContDiff ℝ 2 f := (sq.const_smul (-ε)).sub reg
  have start : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨z,hz,minim⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨_,start⟩ sm.continuous.continuousOn
  have inner : z ∈ ball (0 : ℂ) 1 := by
    refine (mem_closedBall.mp hz).lt_of_ne fun eq => ?_
    have bound := edge z eq
    have le : f z ≤ f 0 := minim start
    rw [dist_zero_right] at eq
    simp only [f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,q,norm_zero,eq] at le
    linarith
  have loc := minim.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds inner) ball_subset_closedBall)
  have nonneg : 0 ≤ Δ f z := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact add_nonneg (d2_nonneg sm.contDiffAt loc 1) (d2_nonneg sm.contDiffAt loc Complex.I)
  have qlap : Δ q z = 4 := (translate_laplacian_complex q z).symm.trans (laplacian_norm_sq_add z)
  have regq : ContDiff ℝ 2 ((-ε) • q) := sq.const_smul (-ε)
  unfold f at nonneg
  rw [regq.contDiffAt.laplacian_sub reg.contDiffAt,
    laplacian_smul _ sq.contDiffAt, qlap, smul_eq_mul] at nonneg
  linarith only [lap z inner,nonneg,he]

private def discTraces (a : ℝ) : Set C(sphere (0 : ℂ) 1, ℝ) :=
  {w | ∃ g : ℂ → ℝ, ContDiff ℝ 2 g ∧ g 0 = a ∧
    (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ Δ g z) ∧ ∀ z : sphere (0 : ℂ) 1, g z = w z}

private theorem convex_discTraces (a : ℝ) : Convex ℝ (discTraces a) := by
  rintro f ⟨u,hu,iu,pu,eu⟩ g ⟨v,hv,iv,pv,ev⟩ s t hs ht h
  have su : ContDiff ℝ 2 (s • u) := hu.const_smul s
  have tv : ContDiff ℝ 2 (t • v) := hv.const_smul t
  refine ⟨s • u + t • v,su.add tv,?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,iu,iv,smul_eq_mul,← add_mul,h,one_mul]
  · intro z hz
    rw [su.contDiffAt.laplacian_add tv.contDiffAt,
      laplacian_smul _ hu.contDiffAt, laplacian_smul _ hv.contDiffAt]
    exact add_nonneg (mul_nonneg hs (pu z hz)) (mul_nonneg ht (pv z hz))
  · intro z
    simp only [Pi.add_apply, Pi.smul_apply, eu, ev, add_apply, smul_apply]

private theorem le_of_mem_closure_discTraces {a c : ℝ} {w : C(sphere (0 : ℂ) 1, ℝ)}
    (hw : w ∈ closure (discTraces a)) (eq : ∀ z, w z = c) : a ≤ c := by
  by_contra! lt
  obtain ⟨ε,he,small⟩ := exists_between (sub_pos.mpr lt)
  obtain ⟨b,⟨g,reg,ig,lap,edge⟩,d⟩ := Metric.mem_closure_iff.mp hw ε he
  have low := disc_center_le_of_laplacian_nonneg reg lap (c := c + ε) (by
    intro z hz
    let p : sphere (0 : ℂ) 1 := ⟨z,hz⟩
    have e := (ContinuousMap.dist_apply_le_dist (f := w) (g := b) p).trans d.le
    rw [eq, Real.dist_eq] at e
    change g p ≤ c + ε
    rw [edge]
    linarith only [(abs_le.mp e).1])
  linarith only [small,ig,low]

/-- Simultaneous rotations preserve the ball and its Haar measure
for every norm on a finite-dimensional complex vector space. -/
theorem le_closedBall_average_of_line_laplacian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {u : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r) (reg : ContDiff ℝ 2 u)
    (pos : ∀ y ∈ closedBall x r, ∀ v : E, 0 ≤ Δ (fun z : ℂ => u (y + z • v)) 0) :
    u x ≤ ⨍ y in closedBall x r, u y ∂ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let S := sphere (0 : ℂ) 1
  let F : C(E × S,ℝ) :=
    ⟨fun p => u (x + (p.2 : ℂ) • (p.1 - x)),reg.continuous.comp (by fun_prop)⟩
  have int := F.curry.continuous.continuousOn.integrableOn_compact
    (μ := ν) (isCompact_closedBall x r)
  have mem : ∀ᵐ y ∂ν.restrict (closedBall x r), F.curry y ∈ discTraces (u x) := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_closedBall] with y hy
    let g := fun z : ℂ => u (x + z • (y - x))
    refine ⟨g, reg.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),
      by simp [g],?_,fun _ => rfl⟩
    intro z hz
    have h := pos _ (smul_sub_mem_closedBall hy (mem_ball_zero_iff.mp hz).le) (y - x)
    rw [← translate_laplacian_complex g z]
    simpa only [g,add_smul,← add_assoc] using h
  refine le_of_mem_closure_discTraces ((convex_discTraces (u x)).set_average_mem_closure
    (measure_closedBall_pos ν x hr).ne' measure_closedBall_lt_top.ne mem int) ?_
  intro z
  rw [setAverage_eq,setAverage_eq,smul_apply,ContinuousMap.integral_apply int]
  exact congrArg ((ν.real (closedBall x r))⁻¹ • ·) (integral_closedBall_rotate ν x r u
    (mem_sphere_zero_iff_norm.mp z.property))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℝ}

/-- The mean inequality in the coordinate sup norm, expressed in the
same line traces used for positive Levi currents. -/
theorem le_closedBall_average_of_lineTrace (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (reg : ContDiff ℝ 2 u)
    (pos : ∀ y ∈ closedBall x r, ∀ v, 0 ≤ lineTrace v u y) :
    u x ≤ ⨍ y in closedBall x r, u y ∂ν := by
  refine le_closedBall_average_of_line_laplacian ν hr reg fun y hy v => ?_
  rw [← lineTrace_eq_laplacian reg.contDiffAt]
  exact pos y hy v

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {W : Set E} {g : E → ℝ}

/-- Curvature remains positive wherever the translated kernel is contained
in the domain. No pointwise bounds on the original weight are required. -/
theorem PositiveLeviCurrent.lineTrace_smooth_nonneg (h : PositiveLeviCurrent μ W g)
    {f : E → ℝ} (hf : Integrable f μ) (b : ContDiffBump (0 : E)) {x : E}
    (sub : closedBall x b.rOut ⊆ W) (eq : EqOn f g (closedBall x b.rOut)) (v : E) :
    0 ≤ lineTrace v (Mollify.smooth μ b f) x :=
  Mollify.lineTrace_smooth_nonneg_of_test hf b sub eq v (h.direction.nonneg v)

end

/-- The L¹ mass on a ball of radius 3r controls the essential supremum
on the concentric ball of radius r. This estimate uses the same Haar
unit in its numerator and denominator. -/
theorem PositiveLeviCurrent.ae_le_of_closedBall (h : PositiveLeviCurrent ν U u)
    {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (sub : closedBall x (3*r) ⊆ U) :
    ∀ᵐ y ∂ν.restrict (closedBall x r), u y ≤
      (ν.real (closedBall (0 : ι → ℂ) r))⁻¹ * ∫ z in closedBall x (3*r), ‖u z‖ ∂ν := by
  let K := closedBall x (3*r)
  let f := K.indicator u
  have hf : Integrable f ν :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (h.integrable.integrableOn_compact_subset sub (isCompact_closedBall _ _))
  have eq : EqOn f u K := fun _ hz => indicator_of_mem hz _
  have mass : (∫ z, ‖f z‖ ∂ν) = ∫ z in K, ‖u z‖ ∂ν := by
    rw [← integral_indicator measurableSet_closedBall]
    simp only [K,f,norm_indicator_eq_indicator_norm]
  let s (n : ℕ) := r / ↑(n+1)
  have hs (n) : 0 < s n := by unfold s; positivity
  let b (n : ℕ) : ContDiffBump (0 : ι → ℂ) := ⟨_, _, half_pos (hs n), half_lt_self (hs n)⟩
  have small (n) : (b n).rOut ≤ r :=
    div_le_self hr.le (Nat.one_le_cast.mpr (Nat.succ_pos n))
  have lim : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
  have ratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => (mul_div_cancel₀ (s n) two_ne_zero).symm.le
  have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := b) lim ratio hf.locallyIntegrable
  filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae ae] with y hy conv
  have incl : closedBall x r ⊆ K := closedBall_subset_closedBall (by linarith)
  rw [← eq (incl hy)]
  refine le_of_tendsto conv (Eventually.of_forall fun n => ?_)
  have sm : ContDiff ℝ 2 (Mollify.smooth ν (b n) f) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
      hf.locallyIntegrable
  refine (le_closedBall_average_of_lineTrace ν (x := y) hr sm ?_).trans ?_
  · intro z hz
    have room : closedBall z (b n).rOut ⊆ K :=
      closedBall_subset_closedBall' (by
        linarith only [small n, mem_closedBall.mp hy, mem_closedBall.mp hz, dist_triangle z y x])
    exact h.lineTrace_smooth_nonneg hf (b n) (room.trans sub) (eq.mono room)
  · obtain ⟨hi,cap⟩ := Mollify.integral_norm_smooth_le (b n) hf
    rw [setAverage_eq, Measure.addHaar_real_closedBall_center, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
    refine (integral_mono hi.integrableOn hi.norm.integrableOn
      (fun z => le_abs_self _)).trans ?_
    exact (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
      (cap.trans_eq mass)

/-- Unlike a classical PSH representative, an arbitrary density can be
changed on a null set. The upper bound is therefore almost everywhere. -/
theorem PositiveLeviCurrent.locally_bddAbove (h : PositiveLeviCurrent ν U u)
    (op : IsOpen U) (x : ι → ℂ) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ᵐ y ∂ν.restrict V, u y ≤ C := by
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have hr : 0 < R/3 := by positivity
  exact ⟨_,closedBall_mem_nhds x hr,_,
    h.ae_le_of_closedBall hr ((closedBall_subset_closedBall (by linarith)).trans sub)⟩

/-- A continuous perturbation of a potential with positive current
is locally integrable and locally essentially bounded above. -/
theorem PositiveLeviCurrent.locally_bddAbove_of_sub
    {f g : (ι → ℂ) → ℝ}
    (h : PositiveLeviCurrent ν U (fun z => f z - g z))
    (op : IsOpen U) (hg : ContinuousOn g U) :
    LocallyIntegrableOn f U ν ∧
      ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ᵐ y ∂ν.restrict V, f y ≤ C := by
  constructor
  · simpa only [Pi.add_def, sub_add_cancel] using
      h.integrable.add (hg.locallyIntegrableOn op.measurableSet)
  intro x hx
  obtain ⟨V,hV,C,cap⟩ := h.locally_bddAbove op x hx
  have near := (hg.continuousAt (op.mem_nhds hx)).preimage_mem_nhds (gt_mem_nhds (lt_add_one (g x)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV near)
  refine ⟨_,ball_mem_nhds x hr,C + (g x + 1),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae_restrict_of_subset (sub.trans Set.inter_subset_left) cap] with y hy bd
  exact (sub_le_iff_le_add.mp bd).trans (add_le_add_right
    (show g y < g x + 1 from (sub hy).2).le _)

end Kahler

