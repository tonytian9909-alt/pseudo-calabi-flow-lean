module

public import PCF.ShortTime.GaugeLimit
public import PCF.ShortTime.ExponentialGlobal
public import PCF.Convergence.StrongLimit
public import PCF.ShortTime.ExponentialStationary
public import PCF.Convergence.StrongRate
public import Kahler.ExponentialShift

/-! # One limiting metric and the two limiting potentials

The integrated pressure difference generally has a nonzero limit.
The same scalar is used in the strong estimate and on the old atlas.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory Set

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {H E F J : Type*} [Fintype J] {a' : ComplexCover (Fin n) J X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F}

/-- The two limits differ by a constant in the actual strong space.
All spatial orders in the old atlas admit exponential estimates from
every positive waiting time. -/
def PairedLimit (b : a.Potential)
    (c : CoverChart H a' ι)
    (u v : ℝ → E) (w : E) : Prop :=
  StrongLimit b c u w ∧
    ∃ k : ℝ, StrongLimit b c v (w + k • c.unit) ∧
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ t ≥ (1:ℝ),
        ‖u t - w‖ + ‖v t - (w + k • c.unit)‖ ≤ C * Real.exp (-δ*t)

variable {c : CoverChart H a' ι}
  {u v : ℝ → E} {z w : E}

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem StrongLimit.add_constant (h : StrongLimit b c u w) (hb : b.Smooth)
    {A : ℝ → ℝ} {δ k B : ℝ} (hd : 0 < δ) (nn : 0 ≤ B)
    (shift : ∀ t ≥ 0, v t = u t + A t • c.unit)
    (err : ∀ t ≥ 0, |A t - k| ≤ B * Real.exp (-δ*t)) :
    StrongLimit b c v (w + k • c.unit) := by
  obtain ⟨p,rep,sm,_,stat,exp,_⟩ := h
  let read := fun z x => c.ev x (ι z)
  have add (z : E) (k : ℝ) (x) :
      read (z + k • c.unit) x = read z x + k := by
    simp only [read,map_add,map_smul,c.ev_unit,smul_eq_mul,mul_one]
  have identity : read (w + k • c.unit) = fun x => read w x - -k := by
    funext x
    rw [add,sub_neg_eq_add]
  have r : b.Represents (p.shift (-k)) (read (w + k • c.unit)) := by
    rw [identity]
    exact rep.shift _
  have reg : a.SmoothScalar (read (w + k • c.unit)) := by
    rw [identity]
    exact fun i => (sm i).sub contDiffOn_const
  have rate : b.ExponentialTo (fun t => read (v t)) (read (w + k • c.unit)) :=
    exp.add_constant (A := A) (fun t ht x => by rw [shift t ht]; exact add _ _ x)
      (add w k) hd nn err
  exact ⟨_,r,reg,hb.of_represents r reg,stat.shift _,rate,
    fun _ _ div conv => rate.eq_of_subsequence div conv⟩

/-- A common cscK endpoint kills the correction to the pressure.
Differentiability at that endpoint then controls the entire tail. -/
theorem StrongLimit.paired (h : StrongLimit b c u w) (hb : b.Smooth)
    (both : c.BothGauges ν z u v) (x : X) (heat : c.FrozenHeat) (mem : w ∈ c.domain)
    (eq : (c.operator ν x heat).P w = (c.exponentialOperator ν x heat).P w)
    {δ : ℝ} (hd : 0 < δ)
    (rate : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (1:ℝ), ‖u t - w‖ ≤ B * Real.exp (-δ*t)) :
    PairedLimit b c u v w := by
  let d := c.changeGauge ν x heat
  obtain ⟨s,_,initial,target,_⟩ := both
  have sol := (c.evolves_iff ν x heat _ _).mp s.2.1
  have r := (c.exponentialEvolves_iff ν x heat _ _).mp target
  have g := c.cauchy ν x heat
  obtain ⟨k,C,hC,cap⟩ := d.scalar_limit sol g (c.exponential_cauchy ν x heat) mem eq hd rate
  have same := d.agreement g.ready sol r (s.1.trans initial.symm)
  obtain ⟨B,hB,bound⟩ := rate
  refine ⟨h,k,h.add_constant hb hd hC (fun _ ht => (same ht).symm) cap,
    δ,B+(B+‖d.one‖*C),hd,add_nonneg hB (add_nonneg hB (mul_nonneg (norm_nonneg _) hC)),?_⟩
  intro t ht
  have pos := zero_le_one.trans ht
  rw [← same pos,add_mul]
  exact add_le_add (bound t ht) (d.adjust_bound (bound t ht) (cap t pos))

/-- Undo the energy translation in the strong norm, using the same
initial energy for every slice and for the limiting potential. -/
theorem StrongLimit.paired_of_rate [CompleteSpace E] [CompleteSpace F]
    (d : c.ContinuationData ν) (high : CoverModel.HigherData d.analysis)
    (atlas : a'.UnitAtlas) (sm : ∀ l, a'.SmoothScalar (c.family.φ l))
    (hb : b.Smooth) (both : c.BothGauges ν z u v)
    {l : H} (stat : (c.family.u l).ConstantScalar)
    (h : StrongLimit b c u (c.restored l (d.cover.energy z)))
    (rate : ParabolicTheory.PositiveExponential (atlasErrors (c := c.family) atlas sm)
      (d.cover.state ∘ d.cover.normalize ∘ u) l) :
    PairedLimit b c u v (c.restored l (d.cover.energy z)) := by
  obtain ⟨δ,hd,cap⟩ := c.positive_strong_rate atlas sm rate
  obtain ⟨mem,eq⟩ := d.restored_pressures high stat (d.cover.energy z)
  refine h.paired hb both (Classical.arbitrary X) d.heat mem eq hd ?_
  obtain ⟨B,hB,bound⟩ := (cap 1 one_pos).1
  obtain ⟨energy,path⟩ := d.normalized_evolution both.1.2.1
  refine ⟨B,hB,fun t ht => ?_⟩
  have pos := one_pos.trans_le ht
  have rep : c.coord (d.cover.state (d.cover.normalize (u t))) = d.cover.normalize (u t) :=
    path.represented t pos
  have e : d.cover.energy (u t) = d.cover.energy z := (energy t pos.le).trans
    (congrArg d.cover.energy both.1.1)
  have lim := bound t ht
  rw [Function.comp_apply,Function.comp_apply,rep] at lim
  change ‖u t - d.cover.energy (u t) • c.unit - c.coord l‖ ≤ _ at lim
  rw [e,sub_right_comm,sub_sub] at lim
  exact lim

end PCF.Flow.NormalizedChart
