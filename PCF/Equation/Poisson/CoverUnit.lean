module

public import PCF.Equation.Charts.CoverSpaces
public import PCF.Equation.Charts.CoverRegularity
import Kahler.Heat.HeatLinearity

/-! # Identifying the unit of the projected Poisson solver

The actual constant function belongs to the strong space and has zero
geometric Laplacian. The kernel determines it up to a factor, and the
pressure gauge at a single state fixes that factor.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory WeightedAverage

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log))

/-- The value of the energy gauge before identifying the unit vector. -/
def meanGauge (u v : E) : ℝ :=
  moment (c.family.b.probability ν) (c.read (log u), c.read (ι v) - c.read (log u)) /
    mass (c.family.b.probability ν) (c.read (log u))

omit [Nonempty X] in
theorem exists_one : ∃ e : E, ∀ x, c.ev x (ι e) = 1 :=
  ⟨c.unit, c.ev_unit⟩

variable {c}

theorem meanGauge_add_one {e : E} (one : ∀ x, c.ev x (ι e) = 1) (u v : E) :
    c.meanGauge u (v + e) = c.meanGauge u v + 1 := by
  have eq : c.read (ι e) = 1 := ContinuousMap.ext one
  have shift := moment_shift (c.family.b.probability ν) (c.read (log u))
    (c.read (ι v) - c.read (log u)) 1
  rw [one_smul, one_mul] at shift
  rw [meanGauge, meanGauge, map_add, map_add, eq, add_sub_right_comm, shift,
    add_div, div_self (mass_pos _ _).ne']

theorem Spaces.unit (s : c.Spaces) (h : H)
    (gauge : ∀ v : E, P.gauge (c.coord h,v) = c.meanGauge (c.coord h) v) :
    ∀ x, c.ev x (ι P.one) = 1 := by
  obtain ⟨e,one⟩ := c.exists_one
  have kernel : P.lap (c.coord h) e = 0 := by
    have eq : (s.split h).symm (P.lap (c.coord h) e,0) = 0 := by
      apply c.sep
      intro x
      rw [s.lap, funext one, ComplexCover.Potential.laplacian_const, map_zero]
    exact congrArg Prod.fst ((s.split h).symm.injective
      (eq.trans (map_zero (s.split h).symm).symm))
  obtain ⟨k,hk⟩ := P.kernel _ (c.adm h) e kernel
  have shift := P.shift _ (c.adm h) 0 k
  rw [gauge, gauge, ← hk, meanGauge_add_one one] at shift
  have : k = 1 := (add_left_cancel shift).symm
  rw [this, one_smul] at hk
  rwa [← hk]

end PCF.Flow.CoverModel
