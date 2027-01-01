module

public import Kahler.ShiftedFredholm
public import Kahler.CoverResolvent
import Mathlib.Tactic.Linarith

/-! # Classical shifted equations from projected Poisson solvability

Work with a single metric and a positive scalar weight. Only the
unshifted operator is assumed onto the projected space. Its kernel is
the constants. The inclusion into the full space of data is compact.
The minimum principle proves uniqueness among *all* C² solutions, even
those not given as elements of the Banach domain.
-/
@[expose] public section
noncomputable section
namespace Kahler.Shifted
open ComplexCover MeasureTheory Function

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {g : a.Potential} {ρ u v f : X → ℝ} {r : ℝ}

section Comparison
variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w ν

/-- Positivity follows from the sign of the operator on the negative set. -/
theorem nonneg (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (hu : a.Twice u)
    (h : ∀ x, 0 ≤ r * u x - ρ x * g.laplacian u x) : ∀ x, 0 ≤ u x := by
  apply g.minimum w ν hu
  intro x hx
  apply neg_of_mul_neg_right _ (hρ x).le
  exact lt_of_le_of_lt (sub_nonneg.mp (h x)) (mul_neg_of_pos_of_neg hr hx)

theorem comparison (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (hu : a.Twice u) (hv : a.Twice v)
    (h : ∀ x, r * u x - ρ x * g.laplacian u x ≤ r * v x - ρ x * g.laplacian v x) :
    ∀ x, u x ≤ v x := by
  have hd : a.Twice (v-u) := fun i => (hv i).sub (hu i)
  have pos : ∀ x, 0 ≤ v x - u x := by
    apply nonneg (g := g) w ν hr hρ hd
    intro x
    have eq : g.laplacian (v-u) x = g.laplacian v x - g.laplacian u x := by
      simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using! g.laplacian_linear hv hu 1 (-1) x
    rw [eq, Pi.sub_apply, mul_sub, mul_sub]
    linarith only [h x]
  exact fun x => sub_nonneg.mp (pos x)

theorem unique (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (hu : a.Twice u) (hv : a.Twice v)
    (h : ∀ x, r * u x - ρ x * g.laplacian u x = r * v x - ρ x * g.laplacian v x) :
    u = v :=
  funext fun x => le_antisymm (comparison w ν hr hρ hu hv (fun y => (h y).le) x)
    (comparison w ν hr hρ hv hu (fun y => (h y).ge) x)

end Comparison

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The target is split as the projected data Y and one scalar. For a
density ratio ρ use background-mean-zero representatives of ρΔ. The
last condition is the inclusion C² ⊆ data, e.g. for Hölder data. -/
structure Realization (g : a.Potential) (ρ : X → ℝ) (L : E →L[ℝ] Y) (one : E) where
  J : E →L[ℝ] Y × ℝ
  compact : IsCompactOperator J
  ev : X → (Y × ℝ) →L[ℝ] ℝ
  sep : ∀ v, (∀ x, ev x (J v) = 0) → v = 0
  unit : ∀ x, ev x (J one) = 1
  regular : ∀ v, a.Twice (fun x => ev x (J v))
  lap : ∀ v x, ev x (L v, 0) = ρ x * g.laplacian (fun y => ev y (J v)) x
  data : ∀ f : X → ℝ, a.Twice f → ∃ y, ∀ x, ev x y = f x

/-- Transport an unweighted realization through multiplication by
1/ρ on the data space. This keeps the same projected Poisson operator
and obtains compactness from the original inclusion. -/
def Realization.reweight {L : E →L[ℝ] Y} {one : E}
    (s : Realization g (fun _ => 1) L one) (hp : ∀ x, ρ x ≠ 0)
    (M : (Y × ℝ) →L[ℝ] Y × ℝ) (mul : ∀ x y, s.ev x (M y) = s.ev x y / ρ x) :
    Realization g ρ L one := by
  let read (x : X) := ρ x • s.ev x
  have cancel (x y) : read x (M y) = s.ev x y := by
    change ρ x * s.ev x (M y) = _
    rw [mul, mul_div_cancel₀ _ (hp x)]
  refine ⟨M.comp s.J, s.compact.clm_comp M, read, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v h => s.sep v (fun x => (cancel x (s.J v)).symm.trans (h x))
  · exact fun x => (cancel x _).trans (s.unit x)
  · intro v
    simp only [ContinuousLinearMap.comp_apply, cancel]
    exact s.regular v
  · intro v x
    simp only [ContinuousLinearMap.comp_apply, cancel]
    change ρ x * s.ev x (L v, 0) = _
    rw [s.lap, one_mul]
  · intro f hf
    obtain ⟨y, hy⟩ := s.data f hf
    exact ⟨M y, fun x => (cancel x _).trans (hy x)⟩

/-- A single unshifted Poisson problem. The fields do not depend on r. -/
structure Projected (g : a.Potential) (ρ : X → ℝ) (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  L : E →L[ℝ] Y
  one : E
  onto : Surjective L
  kernel : ∀ v, L v = 0 → ∃ c : ℝ, v = c • one
  constants : L one = 0
  space : Realization g ρ L one

namespace Projected
variable (p : Projected g ρ E Y)

abbrev val (v : E) (x : X) := p.space.ev x (p.space.J v)

def op (r : ℝ) : E →L[ℝ] Y × ℝ := r • p.space.J - p.L.prod 0

theorem evaluate (r : ℝ) (v : E) (x : X) :
    p.space.ev x (p.op r v) = r * p.val v x - ρ x * g.laplacian (p.val v) x := by
  change p.space.ev x (r • p.space.J v - (p.L v, (0 : ℝ))) = _
  rw [map_sub, map_smul, smul_eq_mul, p.space.lap]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  [CompleteSpace E] [CompleteSpace Y]
include w ν

/-- Use one point as the transverse functional. Its choice plays no
role in the final equation or the comparison argument. -/
theorem bijective_op (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) : Bijective (p.op r) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  apply bijective (m := (p.space.ev x₀).comp p.space.J) p.onto p.kernel p.constants
    (p.space.unit x₀) p.space.compact
  intro v hv
  have hz : p.op r v = 0 := sub_eq_zero.mpr hv
  have eq : p.val v = p.val 0 := by
    apply unique (g := g) w ν hr hρ (p.space.regular v) (p.space.regular 0)
    intro x
    rw [← p.evaluate, ← p.evaluate, hz, map_zero (p.op r)]
  apply p.space.sep
  intro x
  change p.val v x = 0
  rw [eq, val, map_zero, map_zero]

/-- A bounded inverse for each fixed r. No uniform estimate in r or
in the metric is part of this construction. -/
def inverse (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) : (Y × ℝ) ≃L[ℝ] E :=
  let h := p.bijective_op w ν hr hρ
  (ContinuousLinearEquiv.ofBijective (p.op r) (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)).symm

theorem inverse_equation (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (y : Y × ℝ) (x : X) :
    let v := p.val (p.inverse w ν hr hρ y)
    r * v x - ρ x * g.laplacian v x = p.space.ev x y := by
  exact (p.evaluate _ _ _).symm.trans
    (congrArg (p.space.ev x) ((p.inverse w ν hr hρ).symm_apply_apply y))

theorem solve_data (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (y : Y × ℝ) :
    ∃! v, a.Twice v ∧ ∀ x, r * v x - ρ x * g.laplacian v x = p.space.ev x y := by
  let v := p.inverse w ν hr hρ y
  have eq := p.inverse_equation w ν hr hρ y
  refine ⟨p.val v, ⟨p.space.regular v, eq⟩, ?_⟩
  rintro u ⟨hu, he⟩
  exact unique w ν hr hρ hu (p.space.regular v) (fun x => (he x).trans (eq x).symm)

include p in
theorem solve (hr : 0 < r) (hρ : ∀ x, 0 < ρ x) (hf : a.Twice f) :
    ∃! v, a.Twice v ∧ ∀ x, r * v x - ρ x * g.laplacian v x = f x := by
  obtain ⟨y, hy⟩ := p.space.data f hf
  have s := p.solve_data w ν hr hρ y
  simp_rw [hy] at s
  exact s

end Projected
end Kahler.Shifted
