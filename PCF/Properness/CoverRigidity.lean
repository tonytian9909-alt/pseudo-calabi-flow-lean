module

public import PCF.Properness.CoverMinimizer
public import PCF.Properness.CoverPull
public import Kahler.RechartRigidity
public import Kahler.NormalizedUnique

/-! # Rigidity on the normalized slice

The two external statements only compare smooth metrics. The
cocycle transfers minimality to a common base and the local flow
detects equality. Energy normalization then lifts metric uniqueness
to equality of states for the inverse group element.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel.HigherData
open Kahler MeasureTheory PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
  [CompleteSpace E] [CompleteSpace F]
  {r : c.Analysis} (d : HigherData r) {l : H}

theorem constantScalar (hl : IsCscK c.model d.obs l) : (c.family.u l).ConstantScalar :=
  ⟨c.model.Rbar, fun x => (c.charts.scalar_intrinsic l x).symm.trans (hl x)⟩

theorem minimal (minimum : Kahler.External.ChenTianMinimumIn c.family.b ν)
    (hl : IsCscK c.model d.obs l) (h : H) :
    c.model.mabuchi l ≤ c.model.mabuchi h := by
  have p := c.family.represents l
  have q := c.family.represents h
  have s := c.smoothGeometry
  apply sub_nonneg.mp
  exact (p.mabuchi_cocycle a.cutoffs ν q c.background).symm ▸
    minimum c.distance.connected s.background _ _ _ _ p q (s.smooth l) (s.smooth h)
      (d.constantScalar hl)

variable [MulAction a.Aut₀ H] {base : H}
  (act : c.Pullback a.Aut₀ base) (pre : ∀ g x, act.pre g x = g⁻¹ • x)

include pre in
theorem orbit (rigid : Kahler.External.CscKUniquenessIn c.family.b)
    (hl : IsCscK c.model d.obs l) (h : H) (hh : IsCscK c.model d.obs h) :
    ∃ g : a.Aut₀, g • h = l := by
  have p := c.family.represents h
  have q := c.family.represents l
  have s := c.smoothGeometry
  obtain ⟨g,pull⟩ := rigid c.distance.connected s.background _ _ _ _ p q
    (s.smooth h) (s.smooth l) (d.constantScalar hh) (d.constantScalar hl)
  have m := act.moving g⁻¹ h
  rw [show act.pre g⁻¹ = (fun x => g • x) from funext fun x => by rw [pre, inv_inv]] at m
  exact ⟨g⁻¹, c.faithful ((c.family.represents _).eq_of_metric ν r.poincare q
    ((r.normalized _).trans (r.normalized l).symm) (m.same_target pull))⟩

include pre in
def localGeometry [CompleteSpace Y] [TopologicalSpace H] {V Z : Type*}
    (minimum : Kahler.External.ChenTianMinimumIn c.family.b ν) (rigid : Kahler.External.CscKUniquenessIn c.family.b)
    (hl : IsCscK c.model d.obs l) (s : LocalSpectrum V Z c.model d.obs c.coord l) :
    LocalGeometry a.Aut₀ V Z c.model d.obs c.coord l where
  toLocalSpectrum := s
  minimal _ _ low := d.diss_zero_of_minimum fun k => low.trans (d.minimal minimum hl k)
  orbit h _ := d.orbit act pre rigid hl h

include pre in
theorem localGeometries [CompleteSpace Y] {V Z : Type*}
    (minimum : Kahler.External.ChenTianMinimumIn c.family.b ν) (rigid : Kahler.External.CscKUniquenessIn c.family.b) :
    letI := TopologicalSpace.induced c.coord inferInstance
    (∀ l, IsCscK c.model d.obs l → Nonempty (LocalSpectrum V Z c.model d.obs c.coord l)) →
    ∀ l, IsCscK c.model d.obs l → Nonempty (LocalGeometry a.Aut₀ V Z c.model d.obs c.coord l) := by
  let := TopologicalSpace.induced c.coord inferInstance
  intro spec l hl
  exact (spec l hl).map (d.localGeometry act pre minimum rigid hl)

end PCF.Flow.CoverModel.HigherData
