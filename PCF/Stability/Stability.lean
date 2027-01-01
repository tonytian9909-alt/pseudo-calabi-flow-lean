module

public import PCF.Convergence.Limit
public import PCF.Convergence.Rate

/-! # Local stability of metrics versus normalized potentials -/

@[expose] public section
namespace PCF.Flow
open Set

variable {H X : Type*} {m : Model H X} {q : Observables H X} {err : Errors H}

/-- Local basin from Cheng–Tian 1.2, with uniqueness, elliptic estimates and
energy normalization. The limit can differ from the cscK reference metric. -/
def Stability (m : Model H X) (q : Observables H X) (err : Errors H) : Prop :=
  ∀ l : H, IsCscK m q l → ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → H,
    m.Solution ψ (Ici 0) → ∀ s : ℝ, 0 ≤ s →
    (∀ x, |Real.exp (m.F (ψ s) x - m.F l x) - 1| < ε) →
    ∃ y, IsCscK m q y ∧ StableTail err ψ y s

/-- The metric consequences of local stability, applied to the existing
solution by uniqueness. Only the zeroth order needs a specified rate. -/
def MetricStability (m : Model H X) (q : Observables H X) (err : Errors H) : Prop :=
  ∀ l : H, IsCscK m q l → ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → H,
    m.Solution ψ (Ici 0) → ∀ s : ℝ, 0 ≤ s →
    (∀ x, |Real.exp (m.F (ψ s) x - m.F l x) - 1| ≤ ε) →
    ∃ y, IsCscK m q y ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, s ≤ t →
        err.metric 0 (ψ t) y ≤ C * Real.exp (-δ * (t - s))) ∧
      (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, s ≤ t → err.metric k (ψ t) y ≤ B)

/-- Background elliptic comparison after fixing the additive constant.
To bound the k-th order potential error it suffices to control the k-th
metric error. The reverse direction costs two derivatives in RateInputs. -/
def PotentialRecovery (err : Errors H) : Prop :=
  ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ u v, err.potential k u v ≤ D * err.metric k u v

theorem MetricStability.normalized (h : MetricStability m q err)
    (recover : PotentialRecovery err) : Stability m q err := by
  intro l hl
  obtain ⟨ε, hp, basin⟩ := h l hl
  refine ⟨ε, hp, ?_⟩
  intro ψ sol s hs near
  obtain ⟨y, hy, ⟨δ, hd, C, hc, rate⟩, bounded⟩ :=
    basin ψ sol s hs (fun x => (near x).le)
  refine ⟨y, hy, ?_, ?_⟩
  · obtain ⟨D, hD, hle⟩ := recover 0
    refine ⟨δ, hd, D * C, mul_nonneg hD hc, ?_⟩
    intro t ht
    rw [mul_assoc]
    exact (hle _ _).trans (mul_le_mul_of_nonneg_left (rate t ht) hD)
  · intro k
    obtain ⟨B, hb, hB⟩ := bounded k
    obtain ⟨D, hd, hle⟩ := recover k
    exact ⟨D * B, mul_nonneg hd hb,
      fun t ht => (hle _ _).trans (mul_le_mul_of_nonneg_left (hB t ht) hd)⟩

end PCF.Flow
