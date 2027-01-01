module

public import PCF.Stability.EquilibriumWindows
public import PCF.Linearization.Trajectory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel

/-! # The local Cauchy theorem in the energy normalization

Use the pressure with Chen–Zheng *sign* and the gauge
mean(P) = mean(H). This is not in general the exponential gauge (3.7).
The first variation of the energy makes the normalized slice invariant.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter Function PCF.ParabolicTheory
open scoped Topology

variable {H X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Model H X} {G : Operator E F} {T : ℝ} {u : ℝ → E} {φ : ℝ → H}

/-- The invariant slice and path regularity. This part has no dependence
on the pressure formula used by the consuming flow model. -/
structure EnergySlice (G : Operator E F) (coord : H → E)
    (smooth : (ℝ → H) → Set ℝ → Prop) where
  state : E → H
  left : LeftInverse state coord
  energy : E → ℝ
  mean : E → F →L[ℝ] ℝ
  zero : ∀ h, energy (coord h) = 0
  /-- H may consist of smooth potentials, whereas E is only a Hölder space. -/
  regular : E → Prop
  slice : ∀ a ∈ G.U, regular a → energy a = 0 → coord (state a) = a
  first : ∀ (u : ℝ → E) (T t : ℝ), t ∈ Ico 0 T →
    ContinuousOn u (Ico 0 T) → MapsTo u (Ico 0 T) G.U → ∀ y : F,
    HasDerivWithinAt (fun r => G.ι (u r)) y (Ico 0 T) t →
    HasDerivWithinAt (energy ∘ u) (mean (u t) y) (Ico 0 T) t
  gauge : ∀ a ∈ G.U, mean a (G.ι (G.P a)) = mean a (G.H a)
  toStrong : ∀ φ I, smooth φ I →
    ContinuousOn (coord ∘ φ) I ∧
      ∀ t ∈ I, DifferentiableWithinAt ℝ (fun r => G.ι (coord (φ r))) I t
  ofStrong : ∀ a u T, u 0 = coord a → G.Solution u (Ico 0 T) →
    (∀ t ∈ Ico 0 T, energy (u t) = 0) →
    (∀ t ∈ Ico 0 T, regular (u t)) ∧ smooth (state ∘ u) (Ico 0 T)

structure Realization (m : Model H X) (G : Operator E F) where
  coord : H → E
  adm : ∀ h, coord h ∈ G.U
  data : EnergySlice G coord m.smooth
  ev : X → F →L[ℝ] ℝ
  sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z
  potential : ∀ h x, ev x (G.ι (coord h)) = m.potential h x
  log : ∀ h x, ev x (G.H (coord h)) = m.F h x
  pressure : ∀ h x, ev x (G.ι (G.P (coord h))) = m.entropy h - m.P h x

namespace Realization
variable (r : Realization m G)
include r

theorem velocity (h : H) (x : X) : r.ev x (G.velocity (r.coord h)) =
    PCF.velocity (m.F h x) (m.P h x) (m.entropy h) := by
  rw [Operator.velocity, map_sub, r.log, r.pressure, PCF.velocity]
  abel

theorem invariant (s : G.Solution u (Ico 0 T)) (e : r.data.energy (u 0) = 0) :
    ∀ t ∈ Ico 0 T, r.data.energy (u t) = 0 := by
  have d (t) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (r.data.energy ∘ u) 0 (Ico 0 T) t := by
    have a := r.data.first u T t ht s.cont s.adm _ (s.deriv t ht)
    rw [Operator.velocity, map_sub, r.data.gauge _ (s.adm ht), sub_self] at a
    exact a
  intro t ht
  exact ((convex_Ico (0:ℝ) T).is_const_of_fderivWithin_eq_zero
    (fun x hx => (d x hx).differentiableWithinAt)
    (fun x hx => by
      rw [(d x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ico _ _ x hx)]
      ext
      simp) ht (left_mem_Ico.mpr (ht.1.trans_lt ht.2))).trans e

theorem identify {a : H} (init : u 0 = r.coord a) (s : G.Solution u (Ico 0 T)) :
    ∃ ψ, ψ 0 = a ∧ m.Solution ψ (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, r.coord (ψ t) = u t := by
  have z := r.invariant s (by rw [init, r.data.zero])
  obtain ⟨reg,sm⟩ := r.data.ofStrong a u T init s z
  have e (t) (ht : t ∈ Ico 0 T) : r.coord (r.data.state (u t)) = u t :=
    r.data.slice _ (s.adm ht) (reg t ht) (z t ht)
  refine ⟨r.data.state ∘ u, by rw [comp_apply, init, r.data.left a], ⟨sm, ?_⟩, e⟩
  intro t ht x
  rw [← r.velocity, comp_apply, e t ht]
  apply ((r.ev x).hasFDerivAt.comp_hasDerivWithinAt t (s.deriv t ht)).congr_of_mem _ ht
  intro j hj
  rw [comp_apply, ← r.potential, e j hj]
  rfl

theorem lift_on {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (s : m.Solution φ I) : G.Solution (r.coord ∘ φ) I := by
  obtain ⟨c,d⟩ := r.data.toStrong φ _ s.1
  refine ⟨c,fun _ _ => r.adm _,fun t ht => ?_⟩
  have a := (d t ht).hasDerivWithinAt
  suffices derivWithin (fun j => G.ι (r.coord (φ j))) I t =
      G.velocity (r.coord (φ t)) by rw [this] at a; exact a
  apply r.sep
  intro x
  have b := (r.ev x).hasFDerivAt.comp_hasDerivWithinAt t a
  simp only [comp_def, r.potential] at b
  rw [r.velocity, ← b.derivWithin (hI t ht)]
  exact (s.2 t ht x).derivWithin (hI t ht)

theorem lift (s : m.Solution φ (Ico 0 T)) : G.Solution (r.coord ∘ φ) (Ico 0 T) :=
  r.lift_on (uniqueDiffOn_Ico _ _) s

theorem unique (h : G.Ready) : ContinuationEstimates.External.Uniqueness m.criterionEquation := by
  intro φ ψ S T p q e t ht
  apply r.data.left.injective
  exact h.overlap (r.lift p) (r.lift q) (congrArg r.coord e) ht

/-- Supplies the geometric interpretation of the finite-horizon
equilibrium chart used to start the stability argument. -/
def equilibrium {a : E} {τ : ℝ} (c : G.Chart a (2*τ)) (eq : G.velocity a = 0) :
    Equilibrium m (fun h => ‖r.coord h - a‖) G a τ where
  coord := r.coord
  distance := fun _ => rfl
  stationary := eq
  chart := c
  identify := fun _ _ init s _ => r.identify init (s.restrict Ico_subset_Icc_self)

variable [CompleteSpace E]

theorem localInputs (h : G.Ready)
    (loc : ∀ φ I, (∀ t ∈ I, ∃ ψ J, m.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
      m.smooth φ I) : LocalInputs m where
  short := by
    intro a
    obtain ⟨_,hp,T,ht,start⟩ := h.local_start (r.adm a)
    obtain ⟨u,init,s⟩ := start _ (Metric.mem_ball_self hp)
    obtain ⟨ψ,b,d,_⟩ := r.identify init (s.restrict Ico_subset_Icc_self)
    exact ⟨T,ht,ψ,b,d⟩
  overlap := r.unique h
  smooth_local := loc

/-- A compact enclosure in the short-time space (typically a weaker
exponent) must stay inside the ellipticity region. -/
def Enclosed (N : ContinuationEstimates.Norms H m.n) : Prop := ∀ B A : ℝ, ∃ K : Set E,
  IsCompact K ∧ K ⊆ G.U ∧ ∀ h, (∀ x, |m.F h x| ≤ B) →
    N.potential N.α h ≤ A → r.coord h ∈ K

theorem uniform (h : G.Ready) {N : ContinuationEstimates.Norms H m.n} (enc : r.Enclosed N) :
    ContinuationEstimates.UniformStart m.criterionEquation N := by
  intro B A
  obtain ⟨K,k,sub,inside⟩ := enc B A
  obtain ⟨T,hT,start⟩ := h.uniform k sub
  refine ⟨T,hT,fun a f p => ?_⟩
  obtain ⟨u,init,s⟩ := start _ (inside a f p)
  obtain ⟨ψ,b,d,_⟩ := r.identify init (s.restrict Ico_subset_Icc_self)
  exact ⟨ψ,b,d⟩

def criterion [PseudoMetricSpace X] (h : G.Ready) (N : ContinuationEstimates.Norms H m.n)
    (enc : r.Enclosed N) (est : ContinuationEstimates.GradientEstimates m.criterionEquation N)
    (ch : Kahler.External.ChenHe m.n N.q N.α N.background N.potential)
    (loc : ∀ φ I, (∀ t ∈ I, ∃ ψ J, m.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
      m.smooth φ I)
    (tr : ∀ φ s T c, m.smooth φ (Ico s T) →
      m.smooth (fun t => φ (t+c)) (Ico (s-c) (T-c))) : CriterionInputs m :=
  ⟨N,est,⟨ch,r.unique h⟩,r.uniform h enc,loc,tr⟩

end Realization
end PCF.Flow.ParabolicTheory
