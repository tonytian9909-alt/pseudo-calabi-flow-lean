module

public import Kahler.Shifted

/-! # Recovering the unprojected equation from the scalar splitting

The scalar component of the data need not have a prescribed normalization.
The integral of the weighted Laplacian determines it up to the scalar
component of the constant function one. No inverse or compactness argument
on the Banach spaces is required.
-/
@[expose] public section
namespace Kahler.Shifted.Projected
open ComplexCover MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b g : a.Potential} {φ f : X → ℝ}
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : Projected g (fun x => Real.exp (b.ratio g x)) E Y)
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

/-- Cross multiplication with the unit datum cancels the scalar
coordinate. The resulting projected datum has zero background mean. -/
theorem snd_eq_mean [Nonempty X] (h : b.Represents g φ) (d : Y × ℝ)
    (hi : Integrable (fun x => p.space.ev x d) (b.probability ν)) :
    d.2 = (p.space.J p.one).2 * ∫ x, p.space.ev x d ∂b.probability ν := by
  let e := p.space.J p.one
  let z := e.2 • d - d.2 • e
  have hz : z.2 = 0 := by
    simp only [z, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨v, hv⟩ := p.onto z.1
  have proj : (p.L v, (0 : ℝ)) = z := Prod.ext hv hz.symm
  have eq (x : X) : Real.exp (b.ratio g x) * g.laplacian (p.val v) x =
      e.2 * p.space.ev x d - d.2 := by
    unfold val
    rw [← p.space.lap, proj]
    unfold z e
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, p.space.unit, mul_one]
  have mean := g.mean_lap (u := p.val v) w ν (p.space.regular v)
  rw [h.probability_ratio w ν, integral_exp_density (b.continuous_ratio g)] at mean
  simp_rw [eq] at mean
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at mean
  exact (sub_eq_zero.mp mean).symm

include p in
/-- A centered C² datum gives a classical solution of the weighted
Poisson equation with the negative Laplacian convention. -/
theorem poisson (h : b.Represents g φ) (hf : a.Twice f)
    (mean : (∫ x, f x ∂b.probability ν) = 0) :
    ∃ y, a.Twice y ∧ ∀ x, -(Real.exp (b.ratio g x) * g.laplacian y x) = f x := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · exact ⟨f, hf, fun x => empty.elim x⟩
  obtain ⟨d, hd⟩ := p.space.data (-f) (fun i => (hf i).neg)
  have ev : (fun x => p.space.ev x d) = -f := funext hd
  have hi : Integrable (fun x => p.space.ev x d) (b.probability ν) := by
    rw [ev]
    exact ((a.continuous_test hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).neg
  have zero := p.snd_eq_mean w ν h d hi
  rw [ev, Pi.neg_def, integral_neg, mean, neg_zero, mul_zero] at zero
  obtain ⟨v, hv⟩ := p.onto d.1
  have proj : (p.L v, (0 : ℝ)) = d := Prod.ext hv zero.symm
  refine ⟨p.val v, p.space.regular v, fun x => ?_⟩
  unfold val
  rw [← p.space.lap, proj, hd, Pi.neg_apply, neg_neg]

end Kahler.Shifted.Projected
