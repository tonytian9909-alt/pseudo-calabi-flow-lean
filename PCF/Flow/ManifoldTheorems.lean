module

public import Kahler.Covariant.CovariantGerm
public import Kahler.FullScalar
public import Kahler.LocalProper
public import PCF.Flow.ManifoldProblem
public import PCF.Flow.MetricProblem
public import PCF.Properness.FormProperness
public import PCF.Flow.OriginalReferences

/-! # The pseudo-Calabi flow and its limit on the original tangent bundle

The tensor curve is unique on every common forward interval. Its potential
and the limiting potential have zero Aubin–Mabuchi energy. The decay
estimate compares the fundamental forms of the actual tangent metrics.
-/
@[expose] public section
noncomputable section
open Kahler MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator ComplexOrder

namespace PCF.Flow
open Kahler.Covariant

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X} {h : g.IsKahler}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
  {m : ℝ → HermitianField (Fin n) X}
local notation "W" => (Fin n → ℂ)
local notation "A" => ComplexCover.of_manifold (Fin n) X
local notation "D" => ComplexCover.fullAtlas (Fin n) X
local notation "H" => h.toForm.locallyKahler
local notation "J" => 𝓘(ℝ, Fin n → ℂ)

variable (h) in
/-- The background Cᵏ norm of the difference of two fundamental forms. -/
def tangentFormNorm (p q : HermitianField (Fin n) X) (k : ℕ) : ℝ :=
  (H).potential.covariantNorm
    (fun i y => formTensor (Fin n) (p.coeff ((H).old i) y - q.coeff ((H).old i) y)) k

omit [MeasurableSpace X] [BorelSpace X] in
theorem tangentFormNorm_eq {p q : HermitianField (Fin n) X} {φ ψ : X → ℝ}
    {u v : (H).atlas.Potential} (k : ℕ) :
    letI := (H).potential.chartMetric
    HasMetric g.toForm p.toForm φ → HasMetric g.toForm q.toForm ψ →
    (H).potential.Represents u φ → (H).potential.Represents v ψ →
    tangentFormNorm h p q k = (H).potential.formNorm u v k := by
  let := (H).potential.chartMetric
  intro hp hq hu hv
  apply ComplexCover.Potential.covariantNorm_congr
  intro i y hy
  have e := ((H).represented_metric hu hy).trans (hp _ _ ((H).mem hy))
  have f := ((H).represented_metric hv hy).trans (hq _ _ ((H).mem hy))
  change _ = formTensor (Fin n) (u.metric i y - v.metric i y)
  rw [e,f]
  rfl

/-- A smooth solution in the prescribed class on the original manifold.
Uniqueness compares tensors without fixing the gauge of a competitor.
The energy and pressure conditions select the scalar lift. -/
structure TangentFlow (K : g.IsKahler) (ν : Measure W) [ν.IsAddHaarMeasure]
    (g₀ : HermitianField (Fin n) X) (m : ℝ → HermitianField (Fin n) X) (U : ℝ → X → ℝ) :
    Prop where
  initial : m 0 = g₀
  kahler : ∀ t ∈ Ici 0, (m t).IsKahler
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => (m z.1).matrix i z.2)
    (Ici 0 ×ˢ (chartAt W i).target)
  evolution :
    let h := K.toForm.locallyKahler
    letI := h.potential.chartMetric
    MetricEvolution h ν (fun t => (m t).toForm) (Ici 0)
  unique :
    let h := K.toForm.locallyKahler
    letI := h.potential.chartMetric
    ∀ I : Set ℝ, Convex ℝ I → 0 ∈ I → I ⊆ Ici 0 →
      ∀ k : ℝ → HermitianField (Fin n) X, k 0 = g₀ →
        MetricEvolution h ν (fun t => (k t).toForm) I → EqOn m k I
  potential : ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
    (fun z => U z.1 z.2) (Ici 0 ×ˢ univ)
  matrix : ∀ t ∈ Ici 0, ∀ i y, y ∈ (chartAt W i).target →
    (m t).matrix i y = g.matrix i y + (D).hessian (U t) i y
  normalized :
    let b := K.toForm.locallyKahler.potential
    letI := b.chartMetric
    EnergyLevel b ν U (Ici 0) 0
  pressure :
    let b := K.toForm.locallyKahler.potential
    letI := b.chartMetric
    ∀ t ∈ Ici 0, ∃! P, PressureFlowWith b ν U t (Ici 0) P

theorem UniqueMetricFlow.tangentFlow :
    letI := (H).potential.chartMetric
    UniqueMetricFlow (H) ν g₀.toForm U → ∃ m, TangentFlow h ν g₀ m U := by
  let := (H).potential.chartMetric
  intro sol
  obtain ⟨m,init,pos,sm,coeff,eq,uniq⟩ := sol.tangent (h := h) (g₀ := g₀)
  obtain ⟨reg,_,zero,pressure,_⟩ := sol.manifold (h := h) (g₀ := g₀)
  refine ⟨m,init,pos,sm,eq.path,?_,reg,coeff,zero,pressure⟩
  dsimp only
  intro I cv z sub k start path t ht
  by_cases ht0 : t = 0
  · subst t
    exact init.trans start.symm
  have interior := cv.nontrivial_iff_nonempty_interior.mp ⟨t,ht,0,z,ht0⟩
  exact uniq I cv (uniqueDiffOn_convex cv interior) z sub k start path ht

theorem TangentFlow.hasMetric (flow : TangentFlow h ν g₀ m U) {t : ℝ} (ht : t ∈ Ici 0) :
    letI := (H).potential.chartMetric
    HasMetric g.toForm (m t).toForm (U t) := by
  let := (H).potential.chartMetric
  exact fun i y hy => (flow.matrix t ht i.val y hy).symm

/-- At each time the tensor and the zero energy determine the potential.
The competing potential need not be part of a solution. -/
theorem TangentFlow.unique_potential (flow : TangentFlow h ν g₀ m U)
    {t : ℝ} (ht : t ∈ Ici 0) {φ : X → ℝ} {v : (H).atlas.Potential} :
    letI := (H).potential.chartMetric
    HasMetric g.toForm (m t).toForm φ → (H).potential.Represents v φ →
    (H).potential.aubinMabuchi ν v φ = 0 → U t = φ := by
  let := (H).potential.chartMetric
  intro eq rep zero
  obtain ⟨_,⟨u,p,_⟩,_⟩ := flow.pressure t ht
  exact (flow.hasMetric ht).eq_of_level (h := H) eq p rep
    ((flow.normalized t ht u p).trans zero.symm)

/-- A cscK limit in the background class. The decay exponent is chosen
before both the derivative order and time, including time zero. -/
structure TangentLimit (K : g.IsKahler) (ν : Measure W) [ν.IsAddHaarMeasure]
    (m : ℝ → HermitianField (Fin n) X) (U : ℝ → X → ℝ)
    (gLim : HermitianField (Fin n) X) (ψ : X → ℝ) : Prop where
  kahler : gLim.IsKahler
  same : Nonempty (gLim.toForm.diff g.toForm).DeRhamPrimitive
  constantScalar : gLim.fullForm.ConstantScalar
  smooth : ContMDiff J 𝓘(ℝ) ∞ ψ
  matrix : ∀ i y, y ∈ (chartAt W i).target →
    gLim.matrix i y = g.matrix i y + (D).hessian ψ i y
  normalized :
    let b := K.toForm.locallyKahler.potential
    letI := b.chartMetric
    ∃ v, b.Represents v ψ ∧ b.aubinMabuchi ν v ψ = 0
  rate : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
    K.toForm.locallyKahler.potential.scalarNorm (U t - ψ) (k+2) +
      tangentFormNorm K (m t) gLim k ≤ C * Real.exp (-δ * t)

theorem TangentFlow.limit (flow : TangentFlow h ν g₀ m U) :
    letI := (H).potential.chartMetric
    CovariantLimit (H).potential ν U 0 → ∃ gLim ψ, TangentLimit h ν m U gLim ψ := by
  let := (H).potential.chartMetric
  intro conv
  obtain ⟨ψ,v,sm,pos,rep,_,csc,zero,δ,hd,_,rate⟩ := conv.manifold (h := h)
  have reg := ComplexCover.smoothScalar_of_contMDiff sm
  obtain ⟨l,hl,coeff⟩ := h.perturb reg pos
  have eq : HasMetric g.toForm l.toForm ψ := fun i y hy => (coeff i.val y hy).symm
  refine ⟨l,ψ,hl,eq.exact reg,?_,sm,coeff,⟨v,rep,zero⟩,δ,hd,?_⟩
  · have e (j z) (hz : z ∈ ((H).atlas.e j).source) :
        v.metric j z = l.toForm.coeff ((H).old j) z :=
      ((H).represented_metric rep hz).trans (eq _ _ ((H).mem hz))
    exact hl.constantScalar_iff.mpr (((H).constantScalar_iff hl.toForm.locallyKahler e).mpr csc)
  · intro k
    obtain ⟨C,hC,bound⟩ := rate k
    refine ⟨C,hC,fun t ht => ?_⟩
    obtain ⟨_,⟨u,p,_⟩,_⟩ := flow.pressure t ht
    rw [tangentFormNorm_eq (h := h) k (flow.hasMetric ht) eq p rep]
    exact bound t ht u p

/-- From two smooth cohomologous Kähler metrics to a unique global
flow. Properness is read from g on the original finite cover and
is used only for convergence of this flow to a cscK metric. -/
theorem manifold_global_and_limit (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth →
      ∃ m U, TangentFlow K volume g₀ m U ∧
        (FormLimitReferences g.toForm → g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h
  let := h.potential.chartMetric
  intro b ref
  obtain ⟨U,sol,_,conv⟩ := global_and_limit K.toForm volume L.toForm same hn ref
  obtain ⟨m,flow⟩ := sol.tangentFlow (h := K) (g₀ := g₀)
  exact ⟨m,U,flow,fun extra proper =>
    flow.limit (conv (extra.toLocal h (ref.poisson hn b.chartMetric_background volume))
      ((NormalizedChart.formProper_iff volume b).mp (h.properModulo_iff.mpr proper)))⟩

end PCF.Flow
