module

public import Kahler.HolderSpaces.LittleSupport
public import Kahler.FamilyJet
public import Kahler.FamilyComp
public import Kahler.DerivativeEval
import Mathlib.Tactic.NormNum

/-! # Smooth parameter families with fixed support in a little Hölder space

For every order the joint smoothness gives continuity of the next
partial derivative as a field. Evaluation then identifies the Banach
space derivative by the fundamental theorem along lines.
-/
@[expose] public section
namespace Kahler.Little
open Function Set
open scoped ContDiff

universe u v
variable {P : Type u} {W : Type*} {B : Type (max u v)} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K D : Set W} [CompactSpace ↥D] {β : ℝ} (hb : 0 < β) (lt : β < 1)
  {f : P → W → B} (h : ContDiff ℝ ∞ (uncurry f))
  (zero : ∀ p, ∀ z : D, z.val ∉ K → f p z = 0)

include hb lt h zero in
theorem continuous_supported :
    ∃ u : P → supported β D K B, Continuous u ∧ ∀ p, ∀ z : D, supportedEval z (u p) = f p z := by
  obtain ⟨v,hv,e⟩ := exists_continuous_family_on (f := f) (K := D) (β := β)
    (fun _ _ _ => FamilyAt.of_contDiffAt hb lt (h.contDiffAt.of_le (by simp)))
  have mem (p : P) : v p ∈ supported β D K B := by
    intro z hz
    exact (e p z).trans (zero p z hz)
  exact ⟨fun p => ⟨v p,mem p⟩, hv.subtype_mk mem, e⟩

variable [CompleteSpace B]

include hb lt h in
theorem smooth_supported {u : P → supported β D K B}
    (hu : Continuous u) (eq : ∀ p, ∀ z : D, supportedEval z (u p) = f p z) :
    ContDiff ℝ ∞ u := by
  rw [contDiff_infty]
  intro n
  induction n generalizing B with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using hu
  | succ n ih =>
    let g (p : P) (z : W) := fderiv ℝ (fun b => f b z) p
    have hg : ContDiff ℝ ∞ (uncurry g) :=
      ContDiff.fderiv (f := fun (p : P × W) b => f b p.2)
        (h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
        contDiff_fst (by simp)
    have z (p : P) (y : D) (hy : y.val ∉ K) : g p y = 0 := by
      have vanish : (fun b => f b y) = fun _ => 0 :=
        funext fun b => (eq b y).symm.trans ((u b).property y hy)
      unfold g
      rw [vanish, fderiv_const_apply]
    obtain ⟨v,hv,e⟩ := continuous_supported hb lt hg z
    have d := ih hg hv e
    let L : P → P →L[ℝ] supported β D K B := fun p => supportedApply (v p)
    have reg : ContDiff ℝ n L :=
      (supportedApply (β := β) (D := D) (K := K) (E := P) (B := B)).contDiff.comp d
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨L,reg,hasFDerivAt_of_eval supportedEval supportedSep reg.continuous ?_⟩
    intro p y
    have dk : DifferentiableAt ℝ (fun b => f b y) p :=
      ((h.comp (contDiff_id.prodMk (contDiff_const (c := y.val)))).differentiable
        (by simp)) p
    simp_rw [eq]
    rw [show (supportedEval y).comp (L p) = g p y from e p y]
    exact dk.hasFDerivAt

include hb lt h zero in
theorem exists_smooth_supported :
    ∃ u : P → supported β D K B, ContDiff ℝ ∞ u ∧ ∀ p, ∀ z : D, supportedEval z (u p) = f p z := by
  obtain ⟨u,c,e⟩ := continuous_supported hb lt h zero
  exact ⟨u, smooth_supported hb lt h c e, e⟩

end Kahler.Little
