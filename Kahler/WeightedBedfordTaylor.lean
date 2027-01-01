module

public import Kahler.LocalMARestriction
public import Kahler.LocalMAEquality
import Kahler.TestRestriction

/-! # Weighted convergence on a common interior set

Błocki, Vienna notes, Theorem 1.6, with one moving weight and all
Hessian factors equal. The mixed pairing cannot be obtained merely
by testing weak convergence of the measures with a fixed function.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Topology Filter LocalMixed
open scoped ContDiff ComplexOrder

variable {m : ℕ}
local notation "Y" => (Fin m → ℂ)

/-- This is only the local, top-degree, decreasing smooth case.
Both limits and the measure are on exactly the same open set. -/
def WeightedBedfordTaylor (m : ℕ) : Prop :=
  ∀ Ω : Set (Fin m → ℂ), IsOpen Ω →
    ∀ u v, boundedPSH Ω u → boundedPSH Ω v → ∀ μ, IsLocalMA u μ →
    ∀ f g : ℕ → (Fin m → ℂ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ ContinuousPSHOn Ω (f j)) →
      (∀ j, ContDiff ℝ ∞ (g j) ∧ ContinuousPSHOn Ω (g j)) →
      (∀ x : Ω, Antitone (fun j => f j x) ∧ Tendsto (fun j => f j x) atTop (𝓝 (u x))) →
      (∀ x : Ω, Antitone (fun j => g j x) ∧ Tendsto (fun j => g j x) atTop (𝓝 (v x))) →
      ∀ χ : (Fin m → ℂ) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        Tendsto (fun j => ∫ x, χ x * (g j x * topWedgeDensity (form (f j) x))) atTop
          (𝓝 (∫ x : Ω, χ x * v x ∂μ))

variable {D U H : Set (Fin m → ℂ)} {u v : D → ℝ} {μ : Measure D} {χ : (Fin m → ℂ) → ℝ}

theorem exists_energy_cutoff (ch : IsCompact H) (op : IsOpen U) (inc : H ⊆ U) :
    ∃ χ : Y → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ H, χ x = 1) := by
  obtain ⟨w,bd,one⟩ := exists_test_cutoff (Ω := ⟨U,op⟩) ch inc
  exact ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset,bd,one⟩

theorem WeightedBedfordTaylor.interior_pairing (ref : WeightedBedfordTaylor m)
    (op : IsOpen U) (sub : U ⊆ D)
    (pu : boundedPSH D u) (pv : boundedPSH D v) (ma : IsLocalMA u μ)
    {f g : ℕ → Y → ℝ}
    (sf : ∀ j, ContDiff ℝ ∞ (f j) ∧ ∀ x ∈ U, (form (f j) x).PosDef)
    (sg : ∀ j, ContDiff ℝ ∞ (g j) ∧ ∀ x ∈ U, (form (g j) x).PosDef)
    (lf : ∀ x ∈ U, Antitone (fun j => f j x) ∧ Tendsto (fun j => f j x) atTop (𝓝 (extension D u x)))
    (lg : ∀ x ∈ U, Antitone (fun j => g j x) ∧ Tendsto (fun j => g j x) atTop (𝓝 (extension D v x)))
    (sm : ContDiff ℝ ∞ χ) (ck : HasCompactSupport χ) (fit : tsupport χ ⊆ U) :
    Tendsto (fun j => ∫ x, χ x * (g j x * topWedgeDensity (form (f j) x))) atTop
      (𝓝 (∫ x : D, χ x * v x ∂μ)) := by
  have reg {h : Y → ℝ} (p : ContDiff ℝ ∞ h ∧ ∀ x ∈ U, (form h x).PosDef) :
      ContDiff ℝ ∞ h ∧ ContinuousPSHOn U h :=
    ⟨p.1,(continuousPSHOn_iff_gram op (p.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn).mpr
      (fun x hx => (p.2 x hx).posSemidef)⟩
  have lim := ref U op _ _ (pu.restrict sub) (pv.restrict sub) _ (ma.restrict op sub) f g
    (fun j => reg (sf j)) (fun j => reg (sg j))
    (fun x => by simpa only [extension_of_mem (sub x.property)] using! lf x x.property)
    (fun x => by simpa only [extension_of_mem (sub x.property)] using! lg x x.property) χ sm ck fit
  have emb := (IsOpenEmbedding.inclusion sub (op.preimage continuous_subtypeVal)).measurableEmbedding
  have eq := emb.integral_map (μ := μ.comap (inclusion sub)) (fun x : D => χ x * v x)
  rw [emb.map_comap,range_inclusion] at eq
  have same := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ)
    (s := {x : D | x.val ∈ U}) (f := fun x : D => χ x * v x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (fit h)),zero_mul])
  rw [← same,eq]
  exact lim

end Kahler.InverseCapacity
