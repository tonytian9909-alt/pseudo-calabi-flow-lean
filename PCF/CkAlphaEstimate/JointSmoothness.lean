module

public import Kahler.Parabolic.SpatialEvolutionScale
public import PCF.CkAlphaEstimate.HigherAtlas
public import PCF.ShortTime.Spatial
import Mathlib.Tactic.Linarith

/-! # Positive-time joint smoothness in a scale of Banach spaces

At each level the elliptic problem and the density map are the same
inputs as in the short-time problem. The scale relates these to actual
spatial functions by evaluation. No time differentiability of the
pressure, and no norm-continuity in the higher spaces, is assumed.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial ContinuationEstimates Set Metric
open scoped ContDiff Topology

variable {H M κ : Type*} {n : ℕ} {E Y : ℕ → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

def Regular (u : H → κ → Scalar n) (α : ℝ) (h : H) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ i, Bound α (ball 0 1) C (k+2) (u h i)

/-- Static compatibility of a spatial Banach scale. For example, take
levels separated by two derivatives and use the compact embedding from
a strictly higher Hölder order. Only profiles with bounds of every order
need represent the indicated scalar functions. The value V can be either
a potential or a centered potential. The evolution sign is F − Q. -/
structure Realization (E Y : ℕ → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (u : H → κ → Scalar n) (α : ℝ) (V F Q : H → M → ℝ) where
  ev : ∀ j, M → E j →L[ℝ] ℝ
  sep : ∀ j y z, (∀ x, ev j x y = ev j x z) → y = z
  state : ∀ j, H → E j
  inc : ∀ j, E (j+1) →L[ℝ] E j
  poisson : ∀ j, Poisson (E (j+1)) (Y j)
  density : ∀ j, E (j+1) → E j
  smooth : ∀ j z, z ∈ (poisson j).U → ContDiffAt ℝ ∞ (density j) z
  compact : ∀ j, ∃ k : ℕ, ∀ C, ∃ K : Set (E j), IsCompact K ∧
    ∀ h, Regular u α h → (∀ i, Bound α (ball 0 1) C (k+2) (u h i)) → state j h ∈ K
  value : ∀ h, Regular u α h → ∀ j x, ev j x (state j h) = V h x
  admissible : ∀ h, Regular u α h → ∀ j, state (j+1) h ∈ (poisson j).U
  log : ∀ h, Regular u α h → ∀ j x, ev j x (density j (state (j+1) h)) = F h x
  pressure : ∀ h, Regular u α h → ∀ j, ∃ p, (poisson j).residual (state (j+1) h,p) = 0 ∧
    ∀ x, ev j x (inc j p) = Q h x

variable [∀ j, CompleteSpace (E j)] [∀ j, CompleteSpace (Y j)]
  {V F Q : H → M → ℝ}

namespace Realization

variable {u : H → κ → Scalar n} {α : ℝ} (b : Realization E Y u α V F Q)

def velocity (j : ℕ) := ((b.poisson j).evolution (b.inc j) (b.density j)).velocity

theorem smooth_velocity {h : H} (reg : Regular u α h) (j : ℕ) :
    ContDiffAt ℝ ∞ (b.velocity j) (b.state (j+1) h) := by
  have adm := b.admissible h reg j
  exact (b.smooth j _ adm).sub ((b.inc j).contDiff.contDiffAt.comp _
    ((b.poisson j).smooth_pressure adm))

omit [∀ j, CompleteSpace (E j)] [∀ j, CompleteSpace (Y j)] in
theorem velocity_eq {h : H} (reg : Regular u α h) (j : ℕ) (x : M) :
    b.ev j x (b.velocity j (b.state (j+1) h)) = F h x - Q h x := by
  obtain ⟨p, hp, eq⟩ := b.pressure h reg j
  have adm := b.admissible h reg j
  have id := ((b.poisson j).solvable adm).unique ((b.poisson j).equation adm) hp
  unfold velocity Operator.velocity Poisson.evolution
  dsimp only
  rw [map_sub, b.log h reg, id, eq]

/-- Compactness and the scalar velocity equation give the strong
evolution at each order. The pressure map is differentiated through
the normalized elliptic implicit function theorem. -/
theorem smooth_path {I : Set ℝ} (op : IsOpen I) (ord : OrdConnected I) {φ : ℝ → H}
    (bounds : ∀ k : ℕ, ∃ C, ∀ t ∈ I, ∀ i, Bound α (ball 0 1) C (k+2) (u (φ t) i))
    (law : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => V (φ s) x) (F (φ t) x - Q (φ t) x) t) :
    ∀ j, ContDiffOn ℝ ∞ (fun t => b.state j (φ t)) I := by
  have reg (t) (ht : t ∈ I) : Regular u α (φ t) := by
    intro k
    obtain ⟨C, h⟩ := bounds k
    exact ⟨C, h t ht⟩
  refine Scale.time_smooth op ord _ b.velocity b.ev b.sep ?_
    (fun j t ht => b.smooth_velocity (reg t ht) j) ?_
  · intro j
    obtain ⟨k, hk⟩ := b.compact j
    obtain ⟨C, hc⟩ := bounds k
    obtain ⟨K, cp, hK⟩ := hk C
    exact ⟨K, cp, fun t ht => hK _ (reg t ht) (hc t ht)⟩
  · intro j t ht x
    rw [b.velocity_eq (reg t ht)]
    exact (law t ht x).congr_of_eventuallyEq
      (Filter.Eventually.mono (op.mem_nhds ht) fun _ hs => b.value _ (reg _ hs) _ _)

end Realization

variable {d : Equation H M} {N : Norms H d.n} {size : ℕ → H → ℝ} {e : H → ℝ}
  (w : Patches κ d N size e) (s : Spectrum d N e)
  (ell : Elliptic d.n N.α) (par : Parabolic d.n N.α)

include s ell par in
/-- Spatial estimates from the difference quotients are the compactness
input here. Joint regularity is local in time. There is no waiting time
depending on the order at a given interior point. -/
theorem Patches.spacetime (b : Realization E Y w.u N.α V F Q)
    (π : Point d.n → M) (U : Set (Point d.n))
    (evaluate : ∀ j : ℕ, ContDiffOn ℝ j (fun z : E j × Point d.n => b.ev j (π z.2) z.1)
      (univ ×ˢ U))
    {B A r L : ℝ} (hl : 0 < L) {φ : ℝ → H} {I : Set ℝ} (sol : d.solution φ I)
    (sub : Ico r (r+L) ⊆ I)
    (hf : ∀ t ∈ Ico r (r+L), ∀ x, |d.F (φ t) x| ≤ B)
    (hu : ∀ t ∈ Ico r (r+L), N.potential N.α (φ t) ≤ A)
    (law : ∀ t ∈ Ioo r (r+L), ∀ x,
      HasDerivAt (fun z => V (φ z) x) (F (φ t) x - Q (φ t) x) t) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point d.n => V (φ z.1) (π z.2)) (Ioo r (r+L) ×ˢ U) := by
  intro z hz
  obtain ⟨r', hr, ht⟩ := exists_between hz.1.1
  let J := Ioo r' (r+L)
  have small : J ⊆ Ioo r (r+L) := Ioo_subset_Ioo hr.le le_rfl
  have bounds (k : ℕ) : ∃ C, ∀ t ∈ J, ∀ i,
      Bound N.α (ball 0 1) C (k+2) (w.u (φ t) i) := by
    obtain ⟨C, _, h⟩ := w.spatial s ell par B A L (r'-r) hl (sub_pos.mpr hr) k
    refine ⟨C, fun t ht => h φ I sol r sub hf hu t ?_⟩
    exact ⟨by linarith only [ht.1], ht.2⟩
  have time := b.smooth_path isOpen_Ioo ordConnected_Ioo (φ := φ) bounds
    (fun _ ht => law _ (small ht))
  have joint : ContDiffOn ℝ ∞ (fun p : ℝ × Point d.n => V (φ p.1) (π p.2)) (J ×ˢ U) := by
    refine Scale.spacetime (D := E) (f := fun t x => V (φ t) (π x))
      (fun j v x => b.ev j (π x) v) evaluate fun j => ⟨_, time j, ?_⟩
    intro t ht x _
    have all : Regular w.u N.α (φ t) := by
      intro k
      obtain ⟨C, bound⟩ := bounds k
      exact ⟨C, bound t ht⟩
    exact (b.value _ all _ _).symm
  exact (joint z ⟨⟨ht,hz.1.2⟩,hz.2⟩).mono_of_mem_nhdsWithin
    ((continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ⟨ht,hz.1.2⟩)).filter_mono
      nhdsWithin_le_nhds |>.and eventually_mem_nhdsWithin |>.mono fun _ hp => ⟨hp.1,hp.2.2⟩)

end PCF.ParabolicTheory.Higher
