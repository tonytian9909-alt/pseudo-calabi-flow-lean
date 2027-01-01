module

public import Kahler.HolderSpaces.JetCoercivity
public import Kahler.HolderSpaces.JetCompact
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # Ordinary second-order Hölder data on a finite complex atlas

The norm is the maximum of the uniform norm and the ordinary oscillation
seminorms of the real Hessians on the compact chart pieces. The latter
are bounded functions of two points. They need not be continuous on the
diagonal. Both the norm and the space are defined without any auxiliary
lower exponent.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open scoped ENNReal

variable {D B : Type*} [MetricSpace D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f g : D → B} {α M : ℝ}

theorem quotient_add (α : ℝ) (f g : D → B) (z : D × D) :
    quotient α (f+g) z = quotient α f z + quotient α g z := by
  simp only [quotient, Pi.add_apply, add_sub_add_comm, smul_add]

theorem quotient_smul (α c : ℝ) (f : D → B) (z : D × D) :
    quotient α (c • f) z = c • quotient α f z := by
  simp only [quotient, Pi.smul_apply, ← smul_sub, smul_comm c]

theorem quotient_le_iff (hm : 0 ≤ M) (x y : D) :
    ‖quotient α f (x,y)‖ ≤ M ↔ ‖f x - f y‖ ≤ M * dist x y ^ α := by
  by_cases same : x = y
  · rw [same, quotient_diag, norm_zero, sub_self, norm_zero]
    exact iff_of_true hm (mul_nonneg hm (Real.rpow_nonneg dist_nonneg _))
  rw [norm_quotient]
  exact div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr same) α)

end Kahler.Little

namespace Kahler.ComplexCover.Partition
open Little Set
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition) {α β : ℝ}
local notation "W" => ι → ℂ
local notation "H" => (W) →L[ℝ] (W) →L[ℝ] ℝ

/-- Real second derivative in the given chart, including the boundary of the piece. -/
def secondField (f : X → ℝ) (i : κ) (x : w.piece i) : H :=
  fderiv ℝ (fderiv ℝ (f ∘ a.e i)) x.val

/-- Ordinary C² regularity with a full α-Hölder estimate for the Hessian
on each fixed compact piece. The chart constants may be different. -/
def ChartHolder (α : ℝ) (f : X → ℝ) : Prop :=
  a.Twice f ∧ ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : w.piece i,
    ‖w.secondField f i x - w.secondField f i y‖ ≤ M * dist x y ^ α

theorem secondField_add {f h : X → ℝ} (hf : a.Twice f) (hh : a.Twice h)
    (i : κ) (x : w.piece i) :
    w.secondField (f+h) i x = w.secondField f i x + w.secondField h i x := by
  have mem := (a.e i).open_source.mem_nhds (w.piece_subset i x.property)
  ext y z
  have eq := congrArg (fun L : (W) [×2]→L[ℝ] ℝ => L ![y,z])
    (iteratedFDeriv_add_apply (i := 2) ((hf i).contDiffAt mem) ((hh i).contDiffAt mem))
  simp only [add_apply, iteratedFDeriv_two_apply] at eq
  exact eq

theorem secondField_smul (c : ℝ) (f : X → ℝ) (i : κ) (x : w.piece i) :
    w.secondField (c • f) i x = c • w.secondField f i x := by
  unfold secondField
  rw [show (c • f) ∘ a.e i = c • (f ∘ a.e i) by rfl,
    fderiv_const_smul_field, fderiv_const_smul_field]
  rfl

abbrev ClassicalFields := C(X, ℝ) ×
  (∀ i, lp (fun _ : ↥(w.piece i) × ↥(w.piece i) => H) ∞)

def classicalGraph (α : ℝ) : Submodule ℝ w.ClassicalFields where
  carrier := {p | a.Twice p.1 ∧ ∀ i z, p.2 i z = quotient α (w.secondField p.1 i) z}
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const, fun i z => ?_⟩
    change (0 : H) = quotient α (w.secondField (0 : X → ℝ) i) z
    have zero (x) : w.secondField (0 : X → ℝ) i x = 0 := by
      ext y z
      simp [secondField,Function.comp_def]
    simp only [quotient, zero, sub_self, smul_zero]
  add_mem' := by
    intro u v hu hv
    refine ⟨fun i => (hu.1 i).add (hv.1 i), fun i z => ?_⟩
    change u.2 i z + v.2 i z = quotient α (w.secondField (⇑u.1 + ⇑v.1) i) z
    rw [hu.2, hv.2]
    rw [show w.secondField (⇑u.1 + ⇑v.1) i = w.secondField u.1 i + w.secondField v.1 i from
      funext (w.secondField_add hu.1 hv.1 i), quotient_add]
  smul_mem' := by
    intro c u hu
    refine ⟨fun i => contDiffOn_const.mul (hu.1 i), fun i z => ?_⟩
    change c • u.2 i z = quotient α (w.secondField (c • ⇑u.1) i) z
    rw [hu.2]
    rw [show w.secondField (c • ⇑u.1) i = c • w.secondField u.1 i from
      funext (w.secondField_smul c u.1 i), quotient_smul]

abbrev ClassicalHolder (α : ℝ) := ↥(w.classicalGraph α)

variable [CompactSpace X]

instance (α : ℝ) : NormedAddCommGroup (w.ClassicalHolder α) :=
  (w.classicalGraph α).normedAddCommGroup

instance (α : ℝ) : NormedSpace ℝ (w.ClassicalHolder α) :=
  (w.classicalGraph α).normedSpace

/-- Forgetting the Hessian quotients retains the actual potential. -/
def classicalValue (α : ℝ) : w.ClassicalHolder α →L[ℝ] C(X, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (w.classicalGraph α).subtypeL

omit [CompactSpace X] in
theorem classicalValue_injective : Function.Injective (w.classicalValue α) := by
  intro u v eq
  change u.val.1 = v.val.1 at eq
  refine Subtype.ext (Prod.ext eq (funext fun i => ?_))
  exact lp.ext (funext fun z => by rw [u.property.2 i z, v.property.2 i z, eq])

theorem classical_bound (u : w.ClassicalHolder α) (i : κ) (x y : w.piece i) :
    ‖w.secondField (w.classicalValue α u) i x - w.secondField (w.classicalValue α u) i y‖ ≤
      ‖u‖ * dist x y ^ α := by
  have h := (lp.norm_apply_le_norm (by simp) (u.val.2 i) (x,y)).trans
    ((norm_le_pi_norm u.val.2 i).trans (norm_snd_le u.val))
  rw [u.property.2 i (x,y)] at h
  exact (quotient_le_iff (norm_nonneg u) x y).mp h

theorem classical_reg (u : w.ClassicalHolder α) : w.ChartHolder α (w.classicalValue α u) :=
  ⟨u.property.1, fun i => ⟨‖u‖, norm_nonneg _, w.classical_bound u i⟩⟩

/-- Bundle raw scalar data using just the usual Hölder inequalities. -/
def ofChartHolder {f : X → ℝ} (h : w.ChartHolder α f) : w.ClassicalHolder α := by
  have finite (i) : Memℓp (quotient α (w.secondField f i)) ∞ := by
    obtain ⟨M, hm, cap⟩ := h.2 i
    refine memℓp_infty ⟨M, ?_⟩
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact (quotient_le_iff hm x y).mpr (cap x y)
  exact ⟨(⟨f, a.continuous_test h.1⟩, fun i => ⟨_,finite i⟩), h.1, fun _ _ => rfl⟩

omit [CompactSpace X] in
@[simp] theorem classicalValue_ofChartHolder {f : X → ℝ} (h : w.ChartHolder α f) (x : X) :
    w.classicalValue α (w.ofChartHolder h) x = f x := rfl

/-- The ordinary norm of a raw potential is controlled by the usual
zeroth-order and Hessian seminorm bounds with constant one. -/
theorem classical_norm_le_iff (u : w.ClassicalHolder α) {M : ℝ} (hm : 0 ≤ M) :
    ‖u‖ ≤ M ↔ (∀ x, |w.classicalValue α u x| ≤ M) ∧
      ∀ i, ∀ x y : w.piece i,
        ‖w.secondField (w.classicalValue α u) i x - w.secondField (w.classicalValue α u) i y‖ ≤
          M * dist x y ^ α := by
  constructor
  · intro h
    exact ⟨fun x => ((u.val.1.norm_coe_le_norm x).trans (norm_fst_le u.val)).trans h,
      fun i x y => (w.classical_bound u i x y).trans
        (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg dist_nonneg _))⟩
  · rintro ⟨size, cap⟩
    change max ‖u.val.1‖ ‖u.val.2‖ ≤ _
    refine max_le ((u.val.1.norm_le hm).mpr size)
      ((pi_norm_le_iff_of_nonneg hm).mpr fun i => lp.norm_le_of_forall_le hm ?_)
    rintro ⟨x,y⟩
    rw [u.property.2]
    exact (quotient_le_iff hm x y).mpr (cap i x y)

end Kahler.ComplexCover.Partition
