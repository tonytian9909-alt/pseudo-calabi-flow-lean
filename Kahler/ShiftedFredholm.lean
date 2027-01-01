module

public import Kahler.SmoothBranch
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! # Compact perturbations of an operator with a scalar normalization

The unknown and the data may lie in different Banach spaces. The
unperturbed map is only onto the projected data space. A transverse
functional restores its scalar component, and subtracting that
functional back is a compact perturbation.
-/
@[expose] public section
namespace Kahler.Shifted
open Function

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace E] [CompleteSpace Y]

/-- Fredholm alternative after transporting the compact term to the domain. -/
theorem compact_difference {A K : E →L[ℝ] Y} (ha : Bijective A) (hk : IsCompactOperator K)
    (ker : ∀ v, A v = K v → v = 0) : Bijective (K - A : E →L[ℝ] Y) := by
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr ha.1)
    (LinearMap.range_eq_top.mpr ha.2)
  let T : E →L[ℝ] E := e.symm.toContinuousLinearMap.comp K
  have ht : IsCompactOperator T := hk.clm_comp e.symm.toContinuousLinearMap
  rcases ht.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with h|h
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have eq : T v = (1 : ℝ) • v := Module.End.mem_eigenspace_iff.mp hv.1
    rw [one_smul] at eq
    exact (hv.2 (ker v ((e.symm_apply_eq.mp eq).symm))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at h
    have hg : Bijective (fun v => -e ((1 - T : E →L[ℝ] E) v)) :=
      neg_bijective.comp (e.bijective.comp h)
    convert hg using 1
    funext v
    change K v - e v = -e (v - e.symm (K v))
    rw [map_sub, e.apply_symm_apply, neg_sub]

/-- A compact embedding into the full space of data, with the scalar
direction included. No bound on the size of the perturbation is needed. -/
theorem bijective {L : E →L[ℝ] Y} {m : E →L[ℝ] ℝ} {one : E}
    (onto : Surjective L) (kernel : ∀ v, L v = 0 → ∃ c : ℝ, v = c • one)
    (h1 : L one = 0) (hm : m one = 1)
    {J : E →L[ℝ] Y × ℝ} (hj : IsCompactOperator J) (r : ℝ)
    (null : ∀ v, r • J v = (L v, (0 : ℝ)) → v = 0) :
    Bijective (r • J - L.prod 0 : E →L[ℝ] Y × ℝ) := by
  let D := (ContinuousLinearMap.inr ℝ Y ℝ).comp m
  have hd : IsCompactOperator D :=
    (isCompactOperator_of_locallyCompactSpace_dom m).clm_comp (ContinuousLinearMap.inr ℝ Y ℝ)
  have hk : IsCompactOperator (r • J + D : E →L[ℝ] Y × ℝ) := (hj.smul r).add hd
  have eq : (r • J + D) - L.prod m = r • J - L.prod 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change r • J v + ((0 : Y), m v) - (L v, m v) = r • J v - (L v, (0 : ℝ))
    rw [add_sub_assoc]
    simp [sub_eq_add_neg]
  rw [← eq]
  apply compact_difference (SmoothBranch.normalized onto kernel h1 hm) hk
  intro v hv
  apply null
  have hz := DFunLike.congr_fun eq v
  change (r • J + D) v - (L.prod m) v = r • J v - (L v, (0 : ℝ)) at hz
  rw [← hv, sub_self] at hz
  exact sub_eq_zero.mp hz.symm

end Kahler.Shifted
