module

public import Kahler.InteriorLpReference
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # From Euclidean component estimates to interior derivative moments

Gilbarg–Trudinger, Theorem 9.11, is used only for the individual
coordinate derivatives of a C² test. The passage to moments and to
the operator norms of the gradient and Hessian is proved below.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open MeasureTheory Metric Set

variable {d : ℕ} {p : ℝ}
local notation "R" => EuclideanSpace ℝ (Fin d)

/-- One constant for the scalar Lᵖ norms of all first derivatives and
all ordered second derivatives. Both source norms are on the outer set. -/
def RealInteriorLpAt (p : ℝ) (U V : Set R) (a : R → Fin d → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ u : R → ℝ, (∀ y ∈ closure V, ContDiffAt ℝ 2 u y) →
    let L (y) := ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y (axis i) (axis j)
    let B := C * ((∫ y in V, |u y| ^ p ∂volume) ^ (1 / p) +
      (∫ y in V, |L y| ^ p ∂volume) ^ (1 / p))
    (∀ i, (∫ y in U, |fderiv ℝ u y (axis i)| ^ p ∂volume) ^ (1 / p) ≤ B) ∧
    (∀ i j, (∫ y in U, |fderiv ℝ (fderiv ℝ u) y (axis i) (axis j)| ^ p
      ∂volume) ^ (1 / p) ≤ B)

def RealInteriorLp (d : ℕ) (p : ℝ) : Prop :=
  0 < d → 1 < p → ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V →
    IsCompact (closure V) → ∀ a, InteriorMatrix V a →
    ∀ x r, 0 < r → closedBall x r ⊆ V →
    ∃ C : ℝ, 0 ≤ C ∧ RealInteriorLpAt p (ball x r) V a C

/-- GT 9.11 with a common ellipticity bound, coefficient bound and spatial
modulus. Both the parameter and the test are chosen after the constant. -/
def UniformRealInteriorLp (d : ℕ) (p : ℝ) : Prop :=
  0 < d → 1 < p → ∀ I : Set ℝ, IsCompact I →
    ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → IsCompact (closure V) →
    ∀ a : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ,
    (∀ t ∈ I, ∀ x ∈ closure V, ∀ i j, a t x i j = a t x j i) →
    (∃ M : ℝ, 0 < M ∧ ∀ t ∈ I, ∀ x ∈ closure V, ∀ i j, |a t x i j| ≤ M) →
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ I, ∀ x ∈ closure V, ∀ z : EuclideanSpace ℝ (Fin d),
      c * ‖z‖^2 ≤ ∑ i, ∑ j, a t x i j * z i * z j) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ I, ∀ x ∈ closure V, ∀ y ∈ closure V,
      dist x y < δ → ∀ i j, |a t x i j - a t y i j| < ε) →
    ∀ x r, 0 < r → closedBall x r ⊆ V →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, RealInteriorLpAt p (ball x r) V (a t) C

/-- A scalar differential is controlled by its values on the coordinate axes. -/
theorem gradient_norm_le_sum (D : R →L[ℝ] ℝ) : ‖D‖ ≤ ∑ i, ‖D (axis i)‖ := by
  refine D.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have split : x = ∑ i, x i • axis i := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis]
      using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  nth_rw 1 [split]
  rw [map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

private theorem root_sum_bound (hp : 1 ≤ p) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s ^ (1 / p) + t ^ (1 / p)) ^ p ≤ (2 : ℝ) ^ (p - 1) * (s + t) := by
  have nz := (zero_lt_one.trans_le hp).ne'
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i : Bool => if i then s ^ p⁻¹ else t ^ p⁻¹) hp
    (fun i _ => by split <;> positivity)
  simpa [Fintype.sum_bool, one_div, Real.rpow_inv_rpow hs nz, Real.rpow_inv_rpow ht nz] using h

/-- Domination by n components of Lᵖ norm at most B gives a p-th moment bound of n^p B^p. -/
theorem moment_of_components {Y I : Type*} [MeasurableSpace Y] [Fintype I]
    {μ : Measure Y} {f : Y → ℝ} {g : I → Y → ℝ} {B : ℝ}
    (hp : 1 ≤ p) (nn : ∀ y, 0 ≤ f y) (dom : ∀ y, f y ≤ ∑ i, |g i y|)
    (int : ∀ i, Integrable (fun y => |g i y| ^ p) μ)
    (cap : ∀ i, (∫ y, |g i y| ^ p ∂μ) ^ (1 / p) ≤ B) :
    (∫ y, f y ^ p ∂μ) ≤ (Fintype.card I : ℝ) ^ p * B ^ p := by
  have pos := zero_lt_one.trans_le hp
  let n := (Fintype.card I : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have bound (i) : (∫ y, |g i y| ^ p ∂μ) ≤ B ^ p := by
    have nonneg : 0 ≤ ∫ y, |g i y| ^ p ∂μ :=
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have h := Real.rpow_le_rpow (Real.rpow_nonneg nonneg _) (cap i) pos.le
    rwa [one_div, Real.rpow_inv_rpow nonneg pos.ne'] at h
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => Real.rpow_nonneg (nn y) _)
    ((integrable_finsetSum Finset.univ (fun i _ => int i)).const_mul (n ^ (p - 1))) ?_).trans ?_
  · refine ae_of_all _ fun y => (Real.rpow_le_rpow (nn y) (dom y) pos.le).trans ?_
    simpa only [Finset.card_univ] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      Finset.univ (f := fun i => |g i y|) hp (fun _ _ => abs_nonneg _)
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => int i)]
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => bound i)
    rw [Finset.card_univ, nsmul_eq_mul] at sum
    refine (mul_le_mul_of_nonneg_left sum (Real.rpow_nonneg hn (p - 1))).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add_one' hn (by simpa using pos.ne'), sub_add_cancel]

def interiorComponentCost (d : ℕ) (p C : ℝ) : ℝ :=
  (Fintype.card (Fin d ⊕ (Fin d × Fin d)) : ℝ) ^ p * (C ^ p * (2 : ℝ) ^ (p - 1))

theorem interiorComponentCost_nonneg (d : ℕ) (p : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ interiorComponentCost d p C := by
  unfold interiorComponentCost
  positivity

theorem RealInteriorLpAt.moments {U V : Set R} {a : R → Fin d → Fin d → ℝ} {C : ℝ}
    (est : RealInteriorLpAt p U V a C) (hp : 1 < p) (compact : IsCompact (closure V))
    (sub : U ⊆ V) (hC : 0 ≤ C) :
    InteriorMomentAt volume p U V (fun y => matrixOperator (a y)) (interiorComponentCost d p C) := by
  intro u reg
  let I := Fin d ⊕ (Fin d × Fin d)
  let N := (Fintype.card I : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  let g : I → R → ℝ := Sum.elim (fun i y => fderiv ℝ u y (axis i))
    (fun ij y => fderiv ℝ (fderiv ℝ u) y (axis ij.1) (axis ij.2))
  have dom (y) : ‖derivativePair u y‖ ≤ ∑ i, |g i y| := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, derivativePair, Prod.norm_def]
    simp only [g, Sum.elim_inl, Sum.elim_inr, ← Real.norm_eq_abs]
    exact max_le ((gradient_norm_le_sum _).trans (le_add_of_nonneg_right (by positivity)))
      ((hess_norm_le_sum _).trans (le_add_of_nonneg_left (by positivity)))
  have pos := zero_lt_one.trans hp
  have int (i) : IntegrableOn (fun y => |g i y| ^ p) U volume := by
    have c : ContinuousOn (g i) (closure V) := by
      intro y hy
      have d1 := (reg y hy).fderiv_right (m := 1) (by norm_num)
      rcases i with i|⟨j,k⟩
      · exact (d1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
      · exact (((d1.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
          continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
    exact ((c.abs.rpow_const fun _ _ => .inr pos.le).integrableOn_compact compact).mono_set
      (sub.trans subset_closure)
  let S := ∫ y in V, |u y| ^ p ∂volume
  let T := ∫ y in V, |matrixOperator (a y) (fderiv ℝ (fderiv ℝ u) y)| ^ p ∂volume
  have ns : 0 ≤ S := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have nt : 0 ≤ T := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have cap (i) : (∫ y in U, |g i y| ^ p ∂volume) ^ (1 / p) ≤
      C * (S ^ (1 / p) + T ^ (1 / p)) := by
    simp only [T, matrixOperator_apply]
    rcases i with i|⟨j,k⟩
    · exact (est u reg).1 i
    · exact (est u reg).2 j k
  refine (moment_of_components hp.le (fun y => norm_nonneg _) dom int cap).trans ?_
  rw [interiorComponentCost, Real.mul_rpow hC (by positivity), mul_assoc (N ^ p), mul_assoc (C ^ p)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (root_sum_bound hp.le ns nt) (Real.rpow_nonneg hC _))
    (Real.rpow_nonneg hN _)

theorem RealInteriorLp.moments (ref : RealInteriorLp d p) : GilbargTrudinger d p := by
  intro hd hp V op compact a mat x r hr sub
  obtain ⟨C,hC,est⟩ := ref hd hp V op compact a mat x r hr sub
  exact ⟨_, interiorComponentCost_nonneg d p hC,
    est.moments hp compact (ball_subset_closedBall.trans sub) hC⟩

private theorem uniform_lower {I : Set ℝ} {V : Set R} (compact : IsCompact (I ×ˢ closure V))
    {a : ℝ → R → Fin d → Fin d → ℝ} (ha : ∀ t ∈ I, InteriorMatrix V (a t))
    (ca : ∀ i j, ContinuousOn (fun z : ℝ × R => a z.1 z.2 i j) (I ×ˢ closure V)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ I, ∀ x ∈ closure V, ∀ v : R,
      c * ‖v‖^2 ≤ ∑ i, ∑ j, a t x i j * v i * v j := by
  let S := (I ×ˢ closure V) ×ˢ sphere (0 : R) 1
  let Q (z : (ℝ × R) × R) := ∑ i, ∑ j, a z.1.1 z.1.2 i j * z.2 i * z.2 j
  have cont : ContinuousOn Q S := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have v (k : Fin d) : ContinuousOn (fun z : (ℝ × R) × R => z.2 k) S :=
      ((PiLp.continuous_apply _ _ k).comp continuous_snd).continuousOn
    have fst : MapsTo Prod.fst S (I ×ˢ closure V) := fun _ h => h.1
    exact (((ca i j).comp continuousOn_fst fst).mul (v i)).mul (v j)
  have pos : ∀ z ∈ S, 0 < Q z := by
    rintro ⟨⟨t,x⟩,v⟩ ⟨⟨ht,hx⟩,hv⟩
    obtain ⟨l,hl,low⟩ := (ha t ht).2.2.2
    have h := low x hx v
    rw [mem_sphere_zero_iff_norm.mp hv, one_pow, mul_one] at h
    exact hl.trans_le h
  obtain ⟨c,hc,low⟩ := (compact.prod (isCompact_sphere _ _)).exists_forall_le' cont pos
  refine ⟨c,hc,fun t ht x hx v => ?_⟩
  by_cases hz : v = 0
  · simp [hz]
  have nz := norm_ne_zero_iff.mpr hz
  have lower := low ((t,x), ‖v‖⁻¹ • v)
    ⟨⟨ht,hx⟩, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)⟩
  refine (mul_le_mul_of_nonneg_right lower (sq_nonneg ‖v‖)).trans_eq ?_
  unfold Q
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp

theorem UniformRealInteriorLp.moments (ref : UniformRealInteriorLp d p) (hd : 0 < d) (hp : 1 < p)
    {I : Set ℝ} (hI : IsCompact I) {V : Set R} (op : IsOpen V) (compact : IsCompact (closure V))
    {a : ℝ → R → Fin d → Fin d → ℝ} (ha : ∀ t ∈ I, InteriorMatrix V (a t))
    (ca : ∀ i j, ContinuousOn (fun z : ℝ × R => a z.1 z.2 i j) (I ×ˢ closure V))
    (x : R) (r : ℝ) (hr : 0 < r) (sub : closedBall x r ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I,
      InteriorMomentAt volume p (ball x r) V (fun y => matrixOperator (a t y)) C := by
  let F (z : ℝ × R) (ij : Fin d × Fin d) := a z.1 z.2 ij.1 ij.2
  have cont : ContinuousOn F (I ×ˢ closure V) := continuousOn_pi.mpr fun ij => ca _ _
  have k := hI.prod compact
  obtain ⟨M,bound⟩ := k.exists_bound_of_continuousOn cont
  have upper (t) (ht : t ∈ I) (y) (hy : y ∈ closure V) (i j) : |a t y i j| ≤ max M 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (F (t,y)) (i,j)).trans
      ((bound (t,y) ⟨ht,hy⟩).trans (le_max_left _ _))
  have modulus : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ I, ∀ y ∈ closure V, ∀ z ∈ closure V,
      dist y z < δ → ∀ i j, |a t y i j - a t z i j| < ε := by
    intro ε he
    obtain ⟨δ,hδ,small⟩ := Metric.uniformContinuousOn_iff.mp
      (k.uniformContinuousOn_of_continuous cont) ε he
    refine ⟨δ,hδ,fun t ht y hy z hz hyz i j => ?_⟩
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (F (t,y)) (F (t,z)) (i,j)).trans_lt
      (small (t,y) ⟨ht,hy⟩ (t,z) ⟨ht,hz⟩ (by simpa [Prod.dist_eq, hδ] using hyz))
  obtain ⟨C,hC,est⟩ := ref hd hp I hI V op compact a (fun t ht => (ha t ht).1)
    ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), upper⟩ (uniform_lower k ha ca) modulus
    x r hr sub
  exact ⟨_, interiorComponentCost_nonneg d p hC,
    fun t ht => (est t ht).moments hp compact (ball_subset_closedBall.trans sub) hC⟩

end Kahler.Schauder
