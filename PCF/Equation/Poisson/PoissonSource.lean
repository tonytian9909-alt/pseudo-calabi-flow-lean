module

public import PCF.Equation.Poisson.Shifted
public import Kahler.CoverKernel
public import Kahler.Energy.CoverAubinDensity
public import PCF.Equation.Poisson.CoverPressure
public import PCF.ShortTime.Spatial

/-! # Recovering the pressure equation from projected geometric data

The first component of the normalized elliptic equation identifies
the projected Laplacian with the projected source. If both are known
only up to constants, Green's formula selects the representative with
zero moving mean. The pressure gauge never enters this argument.
-/
@[expose] public section
noncomputable section
open Kahler ComplexCover MeasureTheory

namespace PCF.ParabolicTheory.Poisson
variable {ι κ X E F Y : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {u : a.Potential}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (P : Poisson E Y) {q : E}

theorem pressure_lap (hq : q ∈ P.U) : P.lap q (P.pressure q) = P.rhs q :=
  sub_eq_zero.mp (congrArg Prod.fst (P.equation hq))

section Projection
variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
/-- Arbitrary representatives of both projected fields suffice. Neither
constant needs to be supplied as a function of the metric. -/
theorem pressure_projected (hq : q ∈ P.U) (val : E → X → ℝ) (read : Y → X → ℝ)
    (regular : a.Twice (val (P.pressure q)))
    (lap : ∀ v, ∃ k : ℝ, ∀ x, read (P.lap q v) x = u.laplacian (val v) x + k)
    {f : X → ℝ} (rhs : ∃ k : ℝ, ∀ x, read (P.rhs q) x = f x + k) (x : X) :
    u.laplacian (val (P.pressure q)) x = f x - ∫ y, f y ∂u.probability ν := by
  apply u.laplacian_of_projected w ν regular _ x
  obtain ⟨d, hd⟩ := lap (P.pressure q)
  obtain ⟨k, hk⟩ := rhs
  refine ⟨k - d, fun y => ?_⟩
  rw [P.pressure_lap hq] at hd
  rw [← add_sub_assoc, ← hk, hd, add_sub_cancel_right]

end Projection

section Spatial
variable {ρ : X → ℝ} (s : Shifted.Realization u ρ (P.lap q) P.one)

/-- In the LCMA realization the density multiplies the output of Δ.
Only after undoing this factor is a change of representative constant. -/
def readSource (f : Y) (x : X) := s.ev x (f, 0) / ρ x

theorem readSource_lap (hp : ∀ x, ρ x ≠ 0) (v : E) (x : X) :
    P.readSource s (P.lap q v) x = u.laplacian (fun y => s.ev y (s.J v)) x := by
  rw [readSource, s.lap, mul_div_cancel_left₀ _ (hp x)]

theorem pressure_realization (hq : q ∈ P.U) (hp : ∀ x, ρ x ≠ 0) (x : X) :
    u.laplacian (fun y => s.ev y (s.J (P.pressure q))) x = P.readSource s (P.rhs q) x := by
  rw [← P.readSource_lap s hp, P.pressure_lap hq]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
theorem pressure_realization_projected (hq : q ∈ P.U) (hp : ∀ x, ρ x ≠ 0)
    {f : X → ℝ} (rhs : ∃ k : ℝ, ∀ x, P.readSource s (P.rhs q) x = f x + k) (x : X) :
    u.laplacian (fun y => s.ev y (s.J (P.pressure q))) x =
      f x - ∫ y, f y ∂u.probability ν :=
  P.pressure_projected w ν hq (fun v y => s.ev y (s.J v)) (P.readSource s)
    (s.regular _) (fun v => ⟨0, fun y => (P.readSource_lap s hp v y).trans (add_zero _).symm⟩)
    rhs x

end Spatial

section Cover
variable {H : Type*} {n : ℕ} {d : ComplexCover (Fin n) κ X}
  (c : ContinuationEstimates.CoverFamily d H) (j : E →L[ℝ] F) (log : E → F)
  (coord : H → E) (ev : X → F →L[ℝ] ℝ)
  (adm : ∀ h, coord h ∈ P.U)
  (split : H → F ≃L[ℝ] Y × ℝ)
  (lap : ∀ h v x, ev x ((split h).symm (P.lap (coord h) v, 0)) =
    (c.u h).laplacian (fun y => ev y (j v)) x)

/-- Both the exact and the projected source hypotheses below can be
verified in the original fixed coordinates, without normal frames. -/
theorem source_iff_chart (h : H) (k : ℝ) :
    (∀ x, ev x ((split h).symm (P.rhs (coord h), 0)) = (c.frame h x).traceRicci - k) ↔
      ∀ i y, y ∈ (d.e i).source →
        ev (d.e i y) ((split h).symm (P.rhs (coord h), 0)) =
          (((c.u h).metric i y)⁻¹ * c.b.chartRicci i y).trace.re - k := by
  constructor
  · intro rhs i y hy
    rw [rhs, ContinuationEstimates.CoverFamily.frame, c.b.traceRicci_chart _ hy]
  · intro rhs x
    have e := rhs _ _ (d.point_mem x)
    rw [← c.b.traceRicci_chart _ (d.point_mem x), d.point_eq] at e
    exact e

include adm lap in
/-- The `poisson` field for the flow built from P, using exactly the
splitting and Laplacian evaluations of `CoverModel.Spaces`. These are
raw fields, so the model need not already have been constructed. -/
theorem cover_poisson {R : ℝ}
    (source : ∀ h x, ev x ((split h).symm (P.rhs (coord h), 0)) =
      (c.frame h x).traceRicci - R) :
    let G := P.evolution j log
    ∀ h x, (c.u h).laplacian (fun y => ev y (G.ι (G.P (coord h)))) x =
      (c.frame h x).traceRicci - R := by
  intro G h x
  have eq := lap h (P.pressure (coord h)) x
  rw [P.pressure_lap (adm h), source] at eq
  exact eq.symm

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include adm lap in
/-- For a source given modulo constants only its geometric mean needs
to be identified with the scalar R shared by the whole Kähler class. -/
theorem cover_poisson_of_projection {R : ℝ}
    (regular : ∀ v, d.Twice (fun x => ev x (j v)))
    (source : ∀ h, ∃ k : ℝ, ∀ x, ev x ((split h).symm (P.rhs (coord h), 0)) =
      (c.frame h x).traceRicci - k)
    (average : ∀ h, (∫ x, (c.frame h x).traceRicci ∂(c.u h).probability ν) = R) :
    let G := P.evolution j log
    ∀ h x, (c.u h).laplacian (fun y => ev y (G.ι (G.P (coord h)))) x =
      (c.frame h x).traceRicci - R := by
  intro G h x
  obtain ⟨k, hk⟩ := source h
  have eq := P.pressure_projected (u := c.u h) d.cutoffs ν (adm h)
    (fun v y => ev y (j v)) (fun f y => ev y ((split h).symm (f, 0))) (regular _)
    (fun v => ⟨0, fun y => (lap h v y).trans (add_zero _).symm⟩)
    (f := fun y => (c.frame h y).traceRicci)
    ⟨-k, fun y => (hk y).trans (sub_eq_add_neg _ _)⟩ x
  rw [average] at eq
  exact eq

end Cover
end PCF.ParabolicTheory.Poisson
