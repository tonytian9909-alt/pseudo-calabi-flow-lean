module

public import PCF.W1pEstimate.Evolution.CoverGauge
public import PCF.W1pEstimate.Static.CoverBounds
public import PCF.W1pEstimate.Evolution.CoverSmall

/-! # Small density with centered representatives

The two external spatial estimates concern the background Kähler class.
At the coarse threshold one they give constants for φ and P independent
of the solution and of the time interval. The same Ricci bounds and
Poisson equation are used in both normal frames.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Set Static

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} {f : CoverPath b} {t m B C q : ℝ}

/-- The oscillation argument uses the frame normalizing the background. -/
theorem At.poisson_background (v : f.At t m) (x : M) :
    (f.u t).laplacian (f.P t) x = m - (b.frame (f.u t) x).traceRicci := by
  rw [b.frame_traceRicci_swap]
  exact v.poisson x

theorem Ricci.diagonal (hr : f.Ricci t C) (x : M) (i : Fin n) :
    |((b.frame (f.u t) x).ricci (b.frame (f.u t) x).g₀ i i).re| ≤ C :=
  b.frame_ricci_bound (f.u t) x (hr x) i

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (b.energyFamily w ν))
  (hs : UniformMovingSobolev n (b.energyFamily w ν))

include hp hs

/-- The centered case of the two-metric estimate. No independent
pointwise bounds on the potential and pressure occur. Both gradients
in the conclusion are computed directly in the original charts. -/
theorem uniform_centered (hq : 0 < q) (hb : 0 ≤ B) (hc : 0 ≤ C) (m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T ε : ℝ, 0 < ε → ∃ L : ℝ,
      ∀ f : CoverPath b, f.Joint (Ioo 0 T) →
      (∀ r ∈ Ioo 0 T, Nonempty (f.At r m)) →
      (∀ r ∈ Ioo 0 T, Centered (f.φ r) ∧ Centered (f.P r) ∧
        (∀ x i j, -B ≤ (b.frame (f.u r) x).R i j) ∧ f.Ricci r C) →
      (∀ r ∈ Ioo 0 T, ∀ x, |f.F r x| ≤ δ) → ∀ t ∈ Ico ε T,
        sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ L ∧
        sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ L := by
  obtain ⟨A, D, _, hd, bound⟩ := uniform_cover_oscillation w ν hp hs zero_le_one hc m
  obtain ⟨δ, hd₀, hd₁, est⟩ := uniform_small w b ν hs.1 hq hb hc hd A m
  refine ⟨δ, hd₀, hd₁, ?_⟩
  intro T ε he
  obtain ⟨L, hL⟩ := est T ε he
  refine ⟨L, ?_⟩
  intro f joint flow geo small t ht
  have step := hL f joint flow (fun r hr h => by
    obtain ⟨hφ, hP, lower, ric⟩ := geo r hr
    obtain ⟨v⟩ := flow r hr
    have osc := bound (f.u r) h _ _ (f.represents r)
      (fun i => (v.pressure i).of_le (by norm_num)) v.poisson_background ric.diagonal
    exact ⟨hφ.bound (fun x y => (osc x y).1), hP.bound (fun x y => (osc x y).2), lower, ric⟩) small t ht
  rw [F, length_density, length_density_fixed]
  exact step

/-- Uniform estimate for all representatives of the flow. An interior
smallness assumption suffices. Centering both functions internally
avoids assumptions about the initial gauge or its time dependence. -/
theorem uniform_small_of_energy (hq : 0 < q) (hb : 0 ≤ B) (hc : 0 ≤ C) (m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T ε : ℝ, 0 < ε → ∃ L : ℝ,
      ∀ f : CoverPath b, f.Joint (Ioo 0 T) →
      (∀ r ∈ Ioo 0 T, Nonempty (f.At r m)) →
      (∀ r ∈ Ioo 0 T, (∀ x i j, -B ≤ (b.frame (f.u r) x).R i j) ∧ f.Ricci r C) →
      (∀ r ∈ Ioo 0 T, ∀ x, |f.F r x| ≤ δ) → ∀ t ∈ Ico ε T,
        sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ L ∧
        sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ L := by
  obtain ⟨δ, hd, hd₁, est⟩ := uniform_centered w ν hp hs hq hb hc m
  refine ⟨δ, hd, hd₁, ?_⟩
  intro T ε he
  obtain ⟨L, hL⟩ := est T ε he
  refine ⟨L, ?_⟩
  intro f joint flow geo small t ht
  let o := Classical.arbitrary M
  have step := hL (f.center o) (joint.center o isOpen_Ioo) (fun r hr =>
    (flow r hr).map (At.center o)) (fun r hr => by
      obtain ⟨lower, ric⟩ := geo r hr
      refine ⟨Centered.of_point (o := o) (sub_self _), Centered.of_point (o := o) (sub_self _),
        ?_, ric.center o⟩
      intro x i j
      rw [center_curvature]
      exact lower x i j) (fun r hr => by rw [center_density]; exact small r hr) t ht
  rw [center_density] at step
  simpa only [center, ComplexCover.Potential.shift_volume, ComplexCover.Potential.shift_length]
    using step

end PCF.ContinuationEstimates.CoverPath
