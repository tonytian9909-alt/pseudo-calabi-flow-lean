module

public import Kahler.MixedPencil
import Kahler.RealInterpolation

/-! # Green symmetry in the coefficients of a volume pencil

The two endpoint variations use the same interior metric at each
positive sample point. Green symmetry there gives a common derivative.
Sampling is independent of both variations, so the symmetry persists
coefficient by coefficient.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype κ]
  {a : ComplexCover ι κ M} {b v w : a.Potential} {g h : C(M,ℝ)}

/-- Both weights are admissible variations of the first endpoint.
The second endpoint need not belong to the same class. -/
theorem Represents.pencil_symmetry (pg : b.Represents v g) (ph : b.Represents w h)
    (cut : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (u : a.Potential)
    {t : ℝ} (ht : 0 < t) :
    ∃ D : ℝ, HasDerivWithinAt (fun s => (b.segment v s).volumePencil u ν h t) D (Ici 0) 0 ∧
      HasDerivWithinAt (fun s => (b.segment w s).volumePencil u ν g t) D (Ici 0) 0 := by
  rcases isEmpty_or_nonempty M with empty | inhabited
  · refine ⟨0, ?_, ?_⟩ <;>
      simp only [volumePencil, integral_of_isEmpty, mul_zero] <;>
      exact (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt
  have dg := pg.pencil_background_deriv cut ν u h.continuous ht
  have dh := ph.pencil_background_deriv cut ν u g.continuous ht
  have hr := pencil_parameter ht.le
  dsimp only at dg dh
  rw [pairing_comm _ cut ν ph.twice (pg.segment_right u hr).twice, pairing_smul] at dg
  rw [pairing_comm _ cut ν pg.twice (ph.segment_right u hr).twice, pairing_smul,
    pairing_comm _ cut ν ph.twice pg.twice] at dh
  exact ⟨_,dg,dh⟩

/-- Green symmetry of the mixed terms, including the constant and top
coefficients, with no regularity assumption beyond the representatives. -/
theorem Represents.mixedPower_symmetry (pg : b.Represents v g) (ph : b.Represents w h)
    (cut : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (u : a.Potential) (k : ℕ) :
    ∃ D : ℝ, HasDerivWithinAt (fun s => (b.segment v s).mixedPower u ν k h) D (Ici 0) 0 ∧
      HasDerivWithinAt (fun s => (b.segment w s).mixedPower u ν k g) D (Ici 0) 0 := by
  obtain ⟨x,c,hx,coeff,_⟩ := exists_real_samples (Fintype.card ι) zero_lt_one
  choose d dg dh using fun i => pg.pencil_symmetry ph cut ν u (hx i).1
  have variation (z : a.Potential) (f : C(M,ℝ))
      (diff : ∀ i, HasDerivWithinAt (fun s => (b.segment z s).volumePencil u ν f (x i))
        (d i) (Ici 0) 0) :
      HasDerivWithinAt (fun s => (b.segment z s).mixedPower u ν k f)
        (∑ i, c k i * d i) (Ici 0) 0 := by
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (diff i).const_mul (c k i)).congr_of_mem ?_ self_mem_Ici
    intro s _
    rw [mixedPower, coeff _ ((b.segment z s).testedPolynomial_degree u ν f)]
    exact Finset.sum_congr rfl fun i _ => by rw [testedPolynomial_eval _ _ _ _ _ (hx i).1.le]
  exact ⟨_, variation v h dg, variation w g dh⟩

end Kahler.ComplexCover.Potential
