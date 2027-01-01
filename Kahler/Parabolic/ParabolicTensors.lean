module

public import Kahler.Parabolic.ParabolicData
public import Kahler.Parabolic.FrozenDuhamel
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! # Dense forcing from a dense set of homogeneous initial values

A single trajectory solves the inhomogeneous problem in its initial
direction by convolution. Bernstein approximation then fills the whole
continuous path space, without selecting a solution operator.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set TimePath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι D : E →L[ℝ] F}

/-- Finite sums of scalar paths times vectors from a dense set suffice. -/
theorem TimePath.dense_of_tensors (S : AddSubmonoid (TimePath 1 F))
    {A : Set F} (hd : Dense A)
    (tensor : ∀ w : TimePath 1 ℝ, ∀ b ∈ A, w • ContinuousMap.const _ b ∈ S) :
    Dense (S : Set (TimePath 1 F)) := by
  have all (w : TimePath 1 ℝ) (b : F) :
      w • ContinuousMap.const _ b ∈ S.topologicalClosure := by
    let T : F → TimePath 1 F := fun c => w • ContinuousMap.const _ c
    have ct : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
      ((w.continuous.comp continuous_snd).smul continuous_fst)
    exact closure_minimal (s := A) (fun c hc => S.le_topologicalClosure (tensor w c hc))
      (S.isClosed_topologicalClosure.preimage ct) (hd b)
  intro f
  refine S.isClosed_topologicalClosure.mem_of_tendsto (bernsteinApproximation_uniform f)
    (Filter.Eventually.of_forall fun n => ?_)
  exact S.topologicalClosure.sum_mem fun k _ => all (bernstein n k) (f (bernstein.z k))

variable [CompleteSpace E] [CompleteSpace F]

/-- A scalar multiple of one homogeneous initial direction as forcing. -/
theorem Solves.tensor {a : E} {u : ℝ → E} (h : Solves ι D 1 a 0 u) (w : TimePath 1 ℝ) :
    ∃ v, Solves ι D 1 0 (read (w • ContinuousMap.const ↥(Icc (0:ℝ) 1) (ι a))) v := by
  let R (r s : ℝ) := read w s • u r
  let q (s : ℝ) := read w s • a
  have ct : ContinuousOn (Function.uncurry R) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((TimePath.cont w).comp continuousOn_snd mapsTo_snd_prod).smul
      (h.cont.comp continuousOn_fst mapsTo_fst_prod)
  have sol (s : ℝ) : Solves ι D 1 (q s) 0 (fun r => R r s) := by
    refine ⟨h.cont.const_smul _, congrArg (read w s • ·) h.initial, continuousOn_const, ?_⟩
    intro t ht
    simpa only [R, Pi.zero_apply, map_smul, add_zero] using! (h.deriv t ht).const_smul (read w s)
  obtain ⟨v,hv,_⟩ := duhamel_family ct (fun s _ => sol s) ((TimePath.cont w).smul continuousOn_const)
  refine ⟨v, hv.congr zero_le_one (fun _ _ => rfl) ?_⟩
  intro t ht
  simp only [q, at_mem _ ht, map_smul]
  rfl

theorem denseForcing_of_homogeneous
    (hd : Dense {b : F | ∃ a : E, ι a = b ∧ ∃ u, Solves ι D 1 a 0 u}) :
    DenseForcing ι D := by
  let S : AddSubmonoid (TimePath 1 F) := {
    carrier := {f | ∃ u, Solves ι D 1 0 (read f) u}
    zero_mem' := by
      refine ⟨0, Solves.zero.congr zero_le_one (fun _ _ => rfl) ?_⟩
      intro t ht
      simp [at_mem _ ht]
    add_mem' := by
      rintro f g ⟨u,hu⟩ ⟨v,hv⟩
      have h := hu.sub (Solves.zero.sub hv)
      simp only [sub_zero, zero_sub, sub_neg_eq_add] at h
      refine ⟨u + v, h.congr zero_le_one (fun _ _ => rfl) ?_⟩
      intro t ht
      simp [at_mem _ ht] }
  apply TimePath.dense_of_tensors S hd
  rintro w _ ⟨a,rfl,u,hu⟩
  exact hu.tensor w

end Kahler.Parabolic
