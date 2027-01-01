module

public import Kahler.LogBands
public import LCMA.MixedEstimates
public import LCMA.LogModulus
public import LCMA.CriticalSum

/-! # The logarithmic bands of an integrable source

The error term of Claim 5.21 is defined by the unique weak shift
of each band. The decomposition uses no uniform estimate for any
heat kernel.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory LogBands LogModulus
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

variable (ν) in
/-- Both the sup norm and the supremum over 0 < d ≤ 1 refer to v. -/
def LogRepresentative (b : a.Potential) (u : X → ℝ) (δ L : ℝ) : Prop :=
  ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ BddAbove (values v δ) ∧
    ‖v‖ + sSup (values v δ) ≤ L

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 μ
variable {s : ModulusConstants} {Λ t : ℝ} {u f : X → ℝ}

/-- The output equals t Rₜ applied to the individual logarithmic band. -/
def WeakEstimates.bandSolution (e : WeakEstimates w ν g s)
    (hf : AEMeasurable f μ) (ht : 0 < t) (B : ℝ) : H :=
  t • (e.unique t ht ((band_memLp hf B 2).toLp _)).choose

theorem WeakEstimates.bandSolution_eq (e : WeakEstimates w ν g s)
    (hf : AEMeasurable f μ) (ht : 0 < t) (B : ℝ) {v : H}
    (sol : WeakApprox ν g t ((band_memLp hf B 2).toLp _) v) :
    e.bandSolution hf ht B = t • v := by
  have uniq := e.unique t ht ((band_memLp hf B 2).toLp _)
  exact congrArg (t • ·) (uniq.unique uniq.choose_spec.1 sol)

namespace MixedEstimates

variable (e : MixedEstimates w ν g s Λ) (h : ChartSolution ν g u f)

/-- Claim 5.21. The logarithmic cutoff can be chosen independently of t. -/
theorem log_split {R : ℝ} (hR : 0 < R) (ht : 0 < t) :
    sourceError w ν g f t ≤ ENNReal.ofReal Λ * (ENNReal.ofReal (t * Real.exp R) +
      ∑' j : ℕ, eLpNorm (⇑(e.bandSolution (h.source_measurable w ν) ht (2^j * R))) ∞ μ) := by
  have hf := h.source_measurable w ν
  let mem (j : ℕ) := band_memLp hf (2^j * R) 2
  let sol (j : ℕ) := e.unique t ht ((mem j).toLp _)
  exact e.series (z := fun j => (sol j).choose) h ht (Real.exp_pos R).le
    (fun j => band_nonneg f (2^j * R)) (fun x => (LogBands.hasSum f hR x).summable)
    (fun x => by rw [(LogBands.hasSum f hR x).tsum_eq]; exact LogBands.abs_le f R x)
    mem (fun j => (sol j).choose_spec.1)

/-- The only remaining estimate in Corollary 1.8(iv) is the bound
on each actual shifted band. No uniform control of the solution or
of the total series is assumed. -/
theorem log_endpoint_of_band {m K C : ℝ} (hn : 0 < n)
    (hm : (if n = 1 then 1 else (n:ℝ) - 1) < m) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    let δ := exponent n m
    let S := K ^ (n:ℝ)⁻¹
    let A := coefficient δ Λ C S
    (∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ B : ℝ, 1 ≤ B →
      eLpNorm (⇑(e.bandSolution (h.source_measurable w ν) ht B)) ∞ μ ≤
        ENNReal.ofReal (C * (Real.exp (-B) + S * B ^ (-δ)))) →
    ∃ v : C(X, ℝ), ⇑v =ᵐ[μ] u ∧ BddAbove (values v δ) ∧
      ‖v‖ + sSup (values v δ) ≤ (1 + s.D) * A + (2 + s.D) * A * s.α ^ (-δ) := by
  intro δ S A cap
  apply (e.solution h).log_endpoint_of_bands hn hm hK e.density_pos.le hC
  intro t ht le
  have one := one_le_radius ht le
  exact ⟨_,e.log_split h (zero_lt_one.trans_le one) ht,
    fun j => cap t ht le _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one)⟩

/-- Remark 5.23 using the actual band masses. This implication is
available in any dimension in which the L¹ band estimate holds. -/
theorem continuous_of_band_mass {C : ℝ} (hC : 0 ≤ C)
    (int : Integrable (fun x => |f x| * height f x) μ)
    (cap : ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ B : ℝ, 1 ≤ B →
      eLpNorm (⇑(e.bandSolution (h.source_measurable w ν) ht B)) ∞ μ ≤
        ENNReal.ofReal (C * (Real.exp (-B) + B * lpNorm (band f B) 1 μ))) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[μ] u := by
  apply (e.solution h).continuous_of_log_tail (A := Λ * criticalConstant C) int
  intro t ht le
  have one := one_le_radius ht le
  have pos := zero_lt_one.trans_le one
  obtain ⟨summ,bound⟩ := curve_sum (h.source_measurable w ν) pos int
  refine (e.log_split h pos ht).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul e.density_pos.le]
  exact mul_le_mul_of_nonneg_left
    (critical_sum ht le hC (fun j => mul_nonneg (by positivity) lpNorm_nonneg) summ bound
      (fun j => cap t ht le _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one)))
    zero_le

end MixedEstimates
end LCMA
