module

public import Kahler.PairSmoothingSequence
public import Kahler.LocalMAIdentification
public import Kahler.BoundedPSH
import Kahler.Dbar.FlatDbar
import Kahler.CoverSegment
import Mathlib.Tactic.Positivity

/-! # Ordered approximation by smooth strictly plurisubharmonic functions

Normalize both functions using one bound before applying the common
averages. Adding the same decreasing quadratic perturbation to both
preserves the order and the support of the difference. The original
units are restored in the limit.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter ComplexHessian ComplexCoordinates LocalMixed MixedGradient
open scoped Topology ContDiff ComplexOrder

variable {m : ℕ} {C : ℝ}
local notation "W" => (Fin m → ℂ)
variable {D K H L : Set (Fin m → ℂ)} {u v : D → ℝ}

private def perturbed (C : ℝ) (j : ℕ) (f : W → ℝ) (x : W) : ℝ :=
  1 / ((j:ℝ)+1) * mass x + (2*C) * f x + (-C)

private theorem perturbed_smooth (C : ℝ) (j : ℕ) {f : W → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (perturbed C j f) :=
  ((contDiff_const.mul mass_smooth).add (contDiff_const.mul hf)).add contDiff_const

private theorem perturbed_pos (hc : 0 < C) (j : ℕ) {f : W → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : ContinuousPSHOn (interior L) f) :
    ∀ x ∈ interior L, (form (perturbed C j f) x).PosDef := by
  intro x hx
  let d := 1 / ((j:ℝ)+1)
  have sm : ContDiff ℝ 2 f := hf.of_le (by simp)
  have ps : (form f x).PosSemidef :=
    (continuousPSHOn_iff_gram isOpen_interior sm.contDiffOn).mp p x hx
  have eq : form (fun y => d * mass y + (2*C) * f y) x =
      d • (1 : Matrix (Fin m) (Fin m) ℂ) + (2*C) • form f x := by
    simpa only [gram_mass] using gram_real_linear X Y d (2*C)
      (contDiff_ofReal ((mass_smooth (ι := Fin m)).of_le (by simp :
        (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt) (contDiff_ofReal sm.contDiffAt)
  rw [show perturbed C j f = (fun y => d * mass y + (2*C) * f y + (-C)) from rfl,
    form_add_const,eq]
  exact (Matrix.PosDef.one.smul (show 0 < d from Nat.one_div_pos_of_nat)).add_posSemidef
    (ps.smul (mul_pos zero_lt_two hc).le)

private theorem perturbed_limit (hc : 0 < C) {f : ℕ → W → ℝ} {x : W} (hx : x ∈ D)
    (seq : StrictAnti (fun j => f j x) ∧
      Tendsto (fun j => f j x) atTop (𝓝 (extension D (fun y => (u y + C) / (2*C)) x))) :
    Antitone (fun j => perturbed C j (f j) x) ∧
      Tendsto (fun j => perturbed C j (f j) x) atTop (𝓝 (extension D u x)) := by
  rw [extension_of_mem hx] at seq ⊢
  constructor
  · intro i j ij
    have dh : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr ij) 1)
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right dh (mass_nonneg _))
      (mul_le_mul_of_nonneg_left (seq.1.antitone ij) (mul_pos zero_lt_two hc).le)) _
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (mass x)).add
    (seq.2.const_mul (2*C))
  simpa only [zero_mul,zero_add,mul_div_cancel₀ _ (mul_pos zero_lt_two hc).ne',
    add_neg_cancel_right,perturbed] using lim.add_const (-C)

/-- Ordered decreasing approximants for a pair that agrees off K.
The compact support bound H and the regularity region L can be
chosen independently. Choosing H inside the interior of L leaves
a fixed collar for localization of the energy difference. -/
theorem smooth_ordered_pair
    (op : IsOpen D) (pu : boundedPSH D u) (pv : boundedPSH D v) (le : u ≤ v)
    (ck : IsCompact K) (ch : IsCompact H) (cl : IsCompact L)
    (kh : K ⊆ interior H) (ld : L ⊆ D) (eq : ∀ x : D, x.val ∉ K → u x = v x) :
    ∃ f g : ℕ → W → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ ContDiff ℝ ∞ (g j) ∧ f j ≤ g j ∧ tsupport (g j - f j) ⊆ H ∧
        (∀ x ∈ interior L, (form (f j) x).PosDef) ∧ ∀ x ∈ interior L, (form (g j) x).PosDef) ∧
      ∀ x ∈ L, (Antitone (fun j => f j x) ∧
        Tendsto (fun j => f j x) atTop (𝓝 (extension D u x))) ∧
        Antitone (fun j => g j x) ∧ Tendsto (fun j => g j x) atTop (𝓝 (extension D v x)) := by
  obtain ⟨p,A,bu⟩ := pu
  obtain ⟨q,B,bv⟩ := pv
  let C := max 1 (max A B)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let w (h : D → ℝ) := extension D (fun x => (h x + C) / (2*C))
  have hu := p.normalize hc fun x => (bu x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv := q.normalize hc fun x => (bv x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have lw : w u ≤ w v := by
    intro x
    by_cases hx : x ∈ D
    · simp only [w, extension_of_mem hx]
      exact div_le_div_of_nonneg_right (add_le_add_left (le _) _) (mul_pos zero_lt_two hc).le
    simp only [w,extension_of_notMem hx,le_refl]
  have same (x) (hx : x ∉ K) : w u x = w v x := by
    by_cases h : x ∈ D
    · simp only [w,extension_of_mem h,eq ⟨x,h⟩ hx]
    simp only [w,extension_of_notMem h]
  obtain ⟨cu,ub,ps⟩ := hu.extension_properties op
  obtain ⟨cv,vb,qs⟩ := hv.extension_properties op
  obtain ⟨f,g,ok,seq⟩ := PairSmoothing.decreasing volume op ck ch.isClosed cl kh ld
    cu ub ps cv vb qs lw same
  refine ⟨fun j => perturbed C j (f j),fun j => perturbed C j (g j),?_,fun x hx =>
    ⟨perturbed_limit hc (ld hx) (seq x hx).1,perturbed_limit hc (ld hx) (seq x hx).2⟩⟩
  intro j
  obtain ⟨sf,sg,ord,sub,pf,pg⟩ := ok j
  refine ⟨perturbed_smooth _ _ sf,perturbed_smooth _ _ sg,?_,closure_minimal ?_ ch.isClosed,
    perturbed_pos hc j sf pf,perturbed_pos hc j sg pg⟩
  · intro x
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (ord x)
      (mul_pos zero_lt_two hc).le) _) _
  intro x hx
  apply sub
  apply subset_tsupport
  intro h
  have hfg : g j x = f j x := sub_eq_zero.mp h
  apply hx
  simp only [Pi.sub_apply,perturbed,hfg,sub_self]

end Kahler.InverseCapacity
