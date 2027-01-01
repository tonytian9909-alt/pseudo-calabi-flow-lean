module

public import PCF.W1pEstimate.CoverComparison
public import PCF.W1pEstimate.Evolution.CoverWindow
public import PCF.W1pEstimate.GradientTestsOnCharts
import Mathlib.Tactic.Linarith

/-! # Realizing the weighted criterion for a family of potentials

The state space and its representatives are arbitrary. The solution
predicate checks the equations and joint regularity in the interior.
No existence, uniqueness or restart result is used here.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverFamily
open Kahler MeasureTheory Set

variable {H κ M : Type*} {n : ℕ} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  (c : CoverFamily a H) {P : H → M → ℝ}
  (dP : ∀ h i, ContDiffOn ℝ 1 (P h ∘ a.e i) (a.e i).source)

def path (φ : ℝ → H) : CoverPath c.b where
  u := c.u ∘ φ
  φ := c.φ ∘ φ
  P := P ∘ φ
  represents t := c.represents (φ t)
  pressure t := dP (φ t)

/-- The analytic requirements for the estimate, tested on the interior
only. Applications may impose additional conditions at the endpoints. -/
def solves (m : ℝ) (φ : ℝ → H) (I : Set ℝ) : Prop :=
  (c.path dP φ).Joint (interior I) ∧
    ∀ t ∈ interior I, Nonempty ((c.path dP φ).At t m)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Fintype κ]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- Center once on the state space. The slice then commutes with
evaluation on any path. -/
def centeredSlice (x₀ : M) (h : H) : Pressure.Slice M :=
  ((c.path dP (fun _ => h)).center x₀).pressureSlice ν 0

def centeredP (P : H → M → ℝ) (x₀ : M) (h : H) (x : M) := P h x - P h x₀

theorem centered_slice_path (x₀ : M) (φ : ℝ → H) :
    c.centeredSlice dP ν x₀ ∘ φ = ((c.path dP φ).center x₀).pressureSlice ν := by
  funext t
  rfl

theorem centered_moment (x₀ : M) {p : ℝ} (hp : 0 < p) (h : H) :
    c.grad ν p h ^ p = moment (c.centeredSlice dP ν x₀ h).μ (p/2)
      (c.centeredSlice dP ν x₀ h).g := by
  let z := c.center x₀
  rw [← c.center_grad ν x₀ p h, grad_pow _ _ hp]
  change _ = moment (z.moving ν h) (p/2) (fun x => Static.Trace.gradientAt (z.frame h x)^2)
  rw [moment_sq (g := fun x => Static.Trace.gradientAt (z.frame h x))
    (fun _ => Real.sqrt_nonneg _), show 2 * (p/2) = p by ring]

variable {g : Pressure.Geometry n} {o : g.Order} {ω : ℝ → ℝ}

/-- The common charts are built before any pressure approximation is
selected. Centering the pressure commutes with shifts of the window. -/
theorem windows (x₀ : M) (p : CoverPath.Prepared w ν c.b g)
    (σ : SmoothingScale ω o.parameters.allowance) :
    ChartWindows (c.equation (centeredP P x₀) (c.solves dP g.R₀))
      (c.centeredSlice dP ν x₀) o σ a.val w.seminorm κ κ (Fin n → ℂ) ν (c.b.volume ν) := by
  intro L _ φ I sol s sub hf _
  have inside := Ioo_subset_Ico_self.trans sub
  let f := c.path dP φ
  have hd : f.Joint (interior I) := sol.1
  have data := p.charts (f := f) (o := o) σ x₀ isOpen_interior hd sub
    (fun t ht => sol.2 t (inside ht)) (fun t ht => hf t (Ioo_subset_Ico_self ht))
  rw [centered_slice_path]
  exact ⟨_, _, data⟩

variable [Nonempty M] (hp : UniformMovingPoincare (c.b.energyFamily w ν))
  (hs : UniformMovingSobolev n (c.b.energyFamily w ν))
  {q α : ℝ} (hq : 2 * (n : ℝ) < q) (ha : 0 < α) (hl : α < 1)
  (potential : ℝ → H → ℝ) (m : ℝ)

include hp hs

def tested (x₀ : M) :
    TestedFamily (c.equation (centeredP P x₀) (c.solves dP m))
      (c.norms ν hq ha hl potential) := by
  letI := c.b.volume_finite ν
  refine .of_selected_charts (val := a.val) (D := w.seminorm) (κ := κ) (κ' := κ)
    (E := Fin n → ℂ) (μ₀ := ν) (ν := c.b.volume ν) (c.centeredSlice dP ν x₀)
    (c.center_F x₀) (c.centered_moment dP ν x₀
      (zero_lt_one.trans (c.norms ν hq ha hl potential).p_gt)) ?_
  intro B hb
  obtain ⟨g, hg, hm, ready⟩ := CoverPath.prepare w ν hp hs hb m
  obtain ⟨o, order⟩ := g.exists_order (c.norms ν hq ha hl potential).p
  refine ⟨g, hg, o, order, ?_⟩
  intro ω hw
  obtain ⟨σ, _, _, sm⟩ := w.smooths o.parameters.allowance_pos zero_lt_one hw
  refine ⟨σ, sm, ?_⟩
  subst m
  exact c.windows dP w ν x₀ ready σ

/-- Weighted gradient estimates for the original, uncentered pressure. The function
`potential` is carried in the norm record for future regularity results
and no estimate for it is used or asserted here. -/
theorem gradientEstimates :
    GradientEstimates (c.equation P (c.solves dP m)) (c.norms ν hq ha hl potential) := by
  let x₀ := Classical.arbitrary M
  have cmp := c.comparison_of_energy w ν hp hs hq ha hl potential
  have h := GradientEstimates.of_tests (c.tested dP w ν hp hs hq ha hl potential m x₀)
    (cmp (centeredP P x₀) (c.solves dP m))
  refine ⟨?_, cmp P (c.solves dP m)⟩
  intro B hB
  obtain ⟨δ, hδ, estimate⟩ := h.weighted B hB
  refine ⟨δ, hδ, ?_⟩
  intro ω hw L hL
  obtain ⟨γ, K, hγ, bound⟩ := estimate ω hw L hL
  refine ⟨γ, K, hγ, ?_⟩
  intro φ I sol s sub hf near
  exact bound φ I sol s sub hf (fun t ht => (near t ht).sub_const (P (φ t) x₀))

end PCF.ContinuationEstimates.CoverFamily
