module

public import Kahler.Covariant.CovariantBounds

/-! # Ordinary derivatives controlled by covariant derivatives

At each order recover the ordinary derivative from the covariant one
and the connection term. The constants are uniform on a fixed compact
set and only use the connection through one order less than the field.
-/
@[expose] public section
namespace Kahler.Covariant
open Set
open scoped ContDiff TensorNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U K : Set E} {x : E} {m : ℕ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {T : E → Tensor E m}

/-- The Leibniz factor only multiplies the lower-order correction.
Currying the leading derivative preserves its norm. -/
theorem ordinary_succ_bound (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (sm : ContDiffOn ℝ ∞ T U) (hx : x ∈ U) {k : ℕ} {A B D : ℝ}
    (coeff : DerivativeBoundAt Γ k x A) (low : DerivativeBoundAt T k x B)
    (high : DerivativeBoundAt (derivative Γ T) k x D) :
    DerivativeBoundAt T (k+1) x (max B (D + (m : ℝ) * (2^k * A * B))) := by
  let R := fun y => correction E m (Γ y) (T y)
  have hr : ContDiffOn ℝ ∞ R U :=
    ((correction E m).contDiff.comp_contDiffOn reg).clm_apply sm
  have r := coeff.bilinear low (correction E m) op hx reg sm
  rintro (_ | j) hj
  · exact (low 0 (Nat.zero_le k)).trans (le_max_left _ _)
  have le := Nat.le_of_succ_le_succ hj
  have d := high j le
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm
  change ‖iteratedFDeriv ℝ j (L ∘ (fderiv ℝ T - R)) x‖ ≤ D at d
  rw [L.norm_iteratedFDeriv_comp_left, iteratedFDeriv_sub_apply (i := j)
    ((sm.fderiv_of_isOpen op (by simp)).contDiffAt (op.mem_nhds hx))
    ((hr.contDiffAt (op.mem_nhds hx)).of_le (by simp))] at d
  rw [← norm_iteratedFDeriv_fderiv]
  refine le_max_of_le_right ((sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans d)).trans
    (add_le_add le_rfl ((r j le).trans ?_)))
  exact mul_le_mul_of_nonneg_right (norm_correction_le E m)
    (mul_nonneg (mul_nonneg (by positivity) coeff.nonneg) low.nonneg)

/-- A block of orders from j to j+k controls k ordinary derivatives
of the j-th covariant derivative. The induction keeps the actual slot
order, including the j derivative slots in the rank of the correction. -/
theorem ordinary_bound_iterated (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (comp : IsCompact K) (inside : K ⊆ U) (m k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Tensor E m, ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B →
        (∀ i, j ≤ i → i ≤ j+k → ‖iterated Γ T i x‖ ≤ B) →
        DerivativeBoundAt (iterated Γ T j) k x (C * B) := by
  induction k generalizing j with
  | zero =>
    refine ⟨1,zero_le_one,fun T _ x _ B _ cap i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero,one_mul]
    exact cap j le_rfl le_rfl
  | succ k ih =>
    obtain ⟨A,_,coeff⟩ := DerivativeBoundAt.on_compact op reg comp inside k
    obtain ⟨C,hc,low⟩ := ih j
    obtain ⟨D,_,high⟩ := ih (j+1)
    refine ⟨max C (D + ((m+j : ℕ) : ℝ) * (2^k * A * C)),hc.trans (le_max_left _ _),?_⟩
    intro T sm x hx B hb cap
    have lower := low T sm x hx B hb fun i lo hi => cap i lo (by omega)
    have upper := high T sm x hx B hb fun i lo hi => cap i (by omega) (by omega)
    rw [max_mul_of_nonneg _ _ hb,add_mul]
    simpa only [mul_assoc] using ordinary_succ_bound op reg (iterated_smooth op reg sm j)
      (inside hx) (coeff x hx) lower upper

/-- The same constant works for all fields, all points of the compact
set and every common bound on the covariant derivatives through k. -/
theorem ordinary_bound (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (comp : IsCompact K) (inside : K ⊆ U) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Tensor E m, ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B : ℝ, 0 ≤ B → (∀ j ≤ k, ‖iterated Γ T j x‖ ≤ B) →
        DerivativeBoundAt T k x (C * B) := by
  obtain ⟨C,hc,est⟩ := ordinary_bound_iterated op reg comp inside m k 0
  refine ⟨C,hc,fun T sm x hx B hb cap => est T sm x hx B hb ?_⟩
  exact fun i _ hi => cap i (by simpa using hi)

end Kahler.Covariant
