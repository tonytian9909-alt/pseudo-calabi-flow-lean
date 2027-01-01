module

public import Kahler.DoubleEnvelope
public import Kahler.NestedExtremals
public import Kahler.LocalMARestriction
import Mathlib.Tactic.Ring

/-! # First mass estimate on a pair of nested domains

The obstacle lives on the outer domain. Its normalized restriction is
an admissible test on the open predecessor, including when the two
Monge–Ampère operators have been chosen independently.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

section Envelope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
  {h k : Ω → ℝ} {b t : ℝ} {H : Set Ω}

theorem UpperRegularization.bounded (reg : UpperRegularization (relativeSup (boundedPSH Ω) H) h)
    (op : IsOpen Ω) : boundedPSH Ω h := by
  have range := reg.mem (boundedPSH_const Ω (-1))
  exact ⟨reg.psh op,1,fun x => abs_le.mpr ⟨(range x).1,(range x).2.trans zero_le_one⟩⟩

/-- Both obstacles use the same domain and the same order. No condition
on the Monge–Ampère measure is involved in constructing the envelope. -/
theorem exists_ordered_envelope (op : IsOpen Ω) (ph : boundedPSH Ω h) (pk : boundedPSH Ω k)
    (neg : ∀ x, h x ≤ 0) (ord : h ≤ k) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∃ P, IsGreatest {f | boundedPSH Ω f ∧ f ≤ b • h ∧ f ≤ (b+t) • k} P ∧ (b+t) • h ≤ P := by
  have pos := add_nonneg hb ht
  obtain ⟨P,env⟩ := exists_double_envelope op (ph.smul hb) (pk.smul pos)
  refine ⟨P,env,env.2 ⟨ph.smul pos,?_,fun x => mul_le_mul_of_nonneg_left (ord x) pos⟩⟩
  exact fun x => mul_le_mul_of_nonpos_right (le_add_of_nonneg_right ht) (neg x)

end Envelope

variable {m : ℕ} {U V D : Set (Fin m → ℂ)}
  {MA : (D → ℝ) → Measure D} {M : (U → ℝ) → Measure U}
  {P h : D → ℝ} {b t : ℝ}

theorem UpperRegularization.obstacle_mass
    (reg : UpperRegularization (relativeSup (boundedPSH D) (obstacleSet D U)) h)
    (ma : LocalOperator D MA) (mu : LocalOperator U M)
    (ou : IsOpen U) (sub : U ⊆ D) (inc : closure V ⊆ U)
    (ht : 0 < t) (p : boundedPSH D P) (lower : (b+t) • h ≤ P) (upper : P ≤ b • h)
    (fin : relativeCapacity (InverseCapacity.psh U) M (obstacleSet U V) ≠ ⊤) :
    MA P (obstacleSet D V) ≠ ⊤ ∧
      (MA P).real (obstacleSet D V) ≤ t^m * obstacleCapacity U M V := by
  have inside (x : U) : h (inclusion sub x) = -1 := by
    have fit : (Subtype.val ⁻¹' U : Set D) ⊆ obstacleSet D U := preimage_mono subset_closure
    exact reg.eq_neg_one (boundedPSH_const D (-1))
      (interior_maximal fit (ou.preimage continuous_subtypeVal) x.property)
  refine obstacle_mass_on (inclusion sub) ht inside lower upper ?_ (mu.affineScaling ou)
    (ma.restrict_apply mu ou sub p inc) fin
  obtain ⟨ph,C,bd⟩ := p.restrict sub
  have test := ph.const_mul_add bd (inv_pos.mpr ht).le (1 + b / t)
  convert test using 1
  funext x
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

end Kahler.InverseCapacity
