module

public import Kahler.LocalMAEquality
public import Kahler.OrderedEnergy
import Mathlib.Tactic.Linarith

/-! # Boundary truncation in the ordered energy comparison

Absorb the positive constant L into the negative exhaustion ρ.
The same truncation is used for both potentials. Locality on {ρ < -ε}
controls the core, and the two tails cost at most 3 ε times the common
mass bound. The mixed pairing needs the same argument as the two energies.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter Topology

variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {ρ f g : D → ℝ} {ε M : ℝ}

theorem boundedPSH.integrable (p : boundedPSH D f) (μ : Measure D) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨a,C,bd⟩ := p
  exact Integrable.of_bound a.1.measurable.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bd x)

def barrierTrunc (ρ f : D → ℝ) (ε : ℝ) (x : D) : ℝ := max (f x - ε) (2 * ρ x)

namespace barrierTrunc

theorem psh (p : boundedPSH D ρ) (a : boundedPSH D f) (ε : ℝ) :
    boundedPSH D (barrierTrunc ρ f ε) :=
  (a.sub_const ε).pointwise_max (p.smul (show (0:ℝ) ≤ 2 from zero_le_two))

theorem lower (ρ f : D → ℝ) (ε : ℝ) : (2:ℝ) • ρ ≤ barrierTrunc ρ f ε :=
  fun _ => le_max_right _ _

theorem nonpos (neg : ∀ x, ρ x < 0) (hi : ∀ x, f x ≤ 0) (he : 0 ≤ ε) (x) :
    barrierTrunc ρ f ε x ≤ 0 :=
  max_le (sub_nonpos.mpr ((hi x).trans he)) (mul_nonpos_of_nonneg_of_nonpos zero_le_two (neg x).le)

theorem core (lo : ρ ≤ f) (ε : ℝ) :
    EqOn (barrierTrunc ρ f ε) (fun x => f x - ε) {x | ρ x < -ε} := by
  intro x hx
  exact max_eq_left (by linarith only [lo x,show ρ x < -ε from hx])

theorem collar (hi : ∀ x, f x ≤ 0) (x) (hx : -(ε/2) ≤ ρ x) :
    barrierTrunc ρ f ε x = 2 * ρ x :=
  max_eq_right (by linarith only [hi x,hx])

theorem pairing_limit (bt : LocalBedfordTaylor m) (op : IsOpen D) (ma : LocalOperator D MA)
    (p : boundedPSH D ρ) (cont : Continuous ρ) (neg : ∀ x, ρ x < 0)
    (mass : ∀ w, boundedPSH D w → (2:ℝ) • ρ ≤ w → (∀ x, w x ≤ 0) →
      IsFiniteMeasure (MA w) ∧ (MA w).real univ ≤ M)
    (a : boundedPSH D f) (lf : ρ ≤ f) (hf : ∀ x, f x ≤ 0)
    (b : boundedPSH D g) (lg : ρ ≤ g) (hg : ∀ x, g x ≤ 0) :
    Tendsto (fun ε => ∫ x, barrierTrunc ρ g ε x ∂MA (barrierTrunc ρ f ε)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, g x ∂MA f)) := by
  have le : (2:ℝ) • ρ ≤ ρ := fun x => show 2 * ρ x ≤ ρ x by linarith only [neg x]
  obtain ⟨fin,cap⟩ := mass f a (le.trans lf) hf
  apply EnergySegment.tendsto_truncated_integral (ν := fun ε => MA (barrierTrunc ρ f ε))
    (h := barrierTrunc ρ g) (ε := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (b.integrable _) cap
  filter_upwards [self_mem_nhdsWithin] with ε he
  have pos : 0 ≤ ε := le_of_lt he
  obtain ⟨small,bound⟩ := mass _ (psh p a ε) (lower ρ f ε) (nonpos neg hf pos)
  refine ⟨pos,small,bound,(psh p b ε).integrable _,{x | ρ x < -ε},
    (isOpen_lt cont continuous_const).measurableSet,ma.restrict_eq_of_sub_const bt op a
      (psh p a ε) (isOpen_lt cont continuous_const) (core lf ε),core lg ε,?_,?_⟩
  · intro x hx
    rw [abs_of_nonpos (hg x)]
    exact neg_le.mp ((le_of_not_gt hx).trans (lg x))
  intro x hx
  rw [abs_of_nonpos (nonpos neg hg pos x)]
  have l : 2 * ρ x ≤ barrierTrunc ρ g ε x := lower ρ g ε x
  have hh : -ε ≤ ρ x := le_of_not_gt hx
  change -barrierTrunc ρ g ε x ≤ 2 * ε
  linarith only [l,hh]

end barrierTrunc

theorem CompactEnergyComparison.of_barrier (compact : CompactEnergyComparison D MA)
    (bt : LocalBedfordTaylor m) (op : IsOpen D) (ma : LocalOperator D MA)
    (p : boundedPSH D ρ) (cont : Continuous ρ) (neg : ∀ x, ρ x < 0) (bd : ZeroLowerBoundary ρ)
    (mass : ∀ w, boundedPSH D w → (2:ℝ) • ρ ≤ w → (∀ x, w x ≤ 0) →
      IsFiniteMeasure (MA w) ∧ (MA w).real univ ≤ M)
    (a : boundedPSH D f) (b : boundedPSH D g) (lf : ρ ≤ f) (ord : f ≤ g) (hg : ∀ x, g x ≤ 0) :
    Comparison MA m f g := by
  have le : (2:ℝ) • ρ ≤ ρ := fun x => show 2 * ρ x ≤ ρ x by linarith only [neg x]
  have hf (x) := (ord x).trans (hg x)
  have lg := lf.trans ord
  let := (mass f a (le.trans lf) hf).1
  let := (mass g b (le.trans lg) hg).1
  refine Comparison.of_limits (a.integrable _) (b.integrable _) (b.integrable _)
    (barrierTrunc.pairing_limit bt op ma p cont neg mass a lf hf a lf hf)
    (barrierTrunc.pairing_limit bt op ma p cont neg mass b lg hg b lg hg)
    (barrierTrunc.pairing_limit bt op ma p cont neg mass a lf hf b lg hg) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have pos : 0 < ε := he
  obtain ⟨K,ck,out⟩ := bd (ε/2) (half_pos pos)
  have pf := barrierTrunc.psh p a ε
  have pg := barrierTrunc.psh p b ε
  refine compact _ _ pf pg (fun x => max_le_max (sub_le_sub (ord x) (le_refl ε)) le_rfl)
    (mass _ pf (barrierTrunc.lower ρ f ε) (barrierTrunc.nonpos neg hf pos.le)).1
    (mass _ pg (barrierTrunc.lower ρ g ε) (barrierTrunc.nonpos neg hg pos.le)).1 K ck ?_
  intro x hx
  exact (barrierTrunc.collar hf x (out x hx)).trans (barrierTrunc.collar hg x (out x hx)).symm

end Kahler.InverseCapacity
