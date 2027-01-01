module

public import Kahler.Pluripotential.Plurisubharmonic
import Kahler.HarmonicTrace
import Mathlib.Tactic.Linarith

/-! # Addition and translation under harmonic comparison

On the boundary of a disc approximate one summand by a harmonic trace.
It can then be subtracted from the majorant for the sum. The approximation
error enters once for each of the two comparisons.
-/
@[expose] public section
namespace Kahler.ContinuousPSHOn
open Metric Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {u v : E → ℝ}

theorem translate (p : ContinuousPSHOn U u) (y : E)
    (maps : MapsTo (fun x => x - y) V U) :
    ContinuousPSHOn V (fun x => u (x - y)) := by
  refine ⟨p.cont.comp' (continuousOn_id.sub continuousOn_const) maps,?_⟩
  intro x d hd r hr inside h ch hh edge t ht
  have eq (z : ℂ) : x + z • d - y = x - y + z • d := add_sub_right_comm _ _ _
  simp only [eq] at edge ⊢
  exact p.compare _ d hd r hr (fun z hz => by rw [← eq]; exact maps (inside z hz)) h ch hh edge t ht

theorem mul_pos (p : ContinuousPSHOn U u) {a : ℝ} (ha : 0 < a) :
    ContinuousPSHOn U (fun x => a * u x) := by
  refine ⟨continuousOn_const.mul p.cont,?_⟩
  intro x d hd r hr inside h ch hh edge t ht
  rw [← le_inv_mul_iff₀ ha]
  apply p.compare x d hd r hr inside (a⁻¹ • h) (continuousOn_const.mul ch)
    hh.const_smul _ t ht
  exact fun z hz => (le_inv_mul_iff₀ ha).mpr (edge z hz)

theorem add (p : ContinuousPSHOn U u) (q : ContinuousPSHOn U v) :
    ContinuousPSHOn U (u + v) := by
  refine ⟨p.cont.add q.cont,?_⟩
  intro x d hd r hr inside h ch hh edge t ht
  have cu : ContinuousOn (fun z : ℂ => u (x + z • d)) (closedBall 0 r) :=
    p.cont.comp' (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) inside
  let f : C(sphere (0 : ℂ) r,ℝ) :=
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (cu.mono sphere_subset_closedBall)⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨g,hg,near⟩ := exists_harmonic_approximation hr f (half_pos he)
  have cg := hg.continuousOn.mono (subset_univ (closedBall 0 r))
  have harm := hg.mono (subset_univ (ball 0 r))
  have close (z : ℂ) (hz : z ∈ sphere 0 r) : |g z - u (x + z • d)| ≤ ε / 2 := near ⟨z,hz⟩
  have first : u (x + t • d) ≤ g t + ε / 2 := by
    apply p.compare x d hd r hr inside (fun z => g z + ε/2) (cg.add continuousOn_const)
      (harm.add (harmonicOnNhd_const _)) _ t ht
    intro z hz
    linarith only [(abs_le.mp (close z hz)).1]
  have second : v (x + t • d) ≤ h t - g t + ε / 2 := by
    apply q.compare x d hd r hr inside (fun z => h z - g z + ε/2)
      ((ch.sub cg).add continuousOn_const) ((hh.sub harm).add (harmonicOnNhd_const _)) _ t ht
    intro z hz
    have sum : u (x + z • d) + v (x + z • d) ≤ h z := edge z hz
    linarith only [sum,(abs_le.mp (close z hz)).2]
  rw [Pi.add_apply]
  linarith only [first,second]

theorem convex_combination (p : ContinuousPSHOn U u) (q : ContinuousPSHOn U v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) :
    ContinuousPSHOn U (fun x => a * u x + b * v x) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h,zero_add] at sum
    simpa only [← h,sum,zero_mul,one_mul,zero_add] using q
  rcases hb.eq_or_lt with k | k
  · rw [← k,add_zero] at sum
    simpa only [← k,sum,zero_mul,one_mul,add_zero] using p
  exact (p.mul_pos h).add (q.mul_pos k)

end Kahler.ContinuousPSHOn
