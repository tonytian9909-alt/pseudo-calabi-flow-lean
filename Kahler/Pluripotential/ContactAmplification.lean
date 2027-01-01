module

public import Kahler.Pluripotential.ContactRestriction
public import Kahler.Pluripotential.ContactDensity
public import Kahler.Pluripotential.EnvelopeDomination

/-! # The Monge–Ampère mass of an amplified obstacle

If the original potential represents a Kähler metric, amplifying it by
r ≥ 1 costs at most rⁿ in the volume comparison. The amplified form
is tested wherever it is semipositive, including at all contact points.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A relative form bound gives the determinant bound even when the
smaller form is singular. -/
theorem Contact.det_le_of_smul_sub_posSemidef {G H : Matrix ι ι ℂ} {r : ℝ}
    (hn : 0 < Fintype.card ι) (hg : G.PosDef) (hh : H.PosSemidef)
    (le : ((r : ℂ) • G - H).PosSemidef) :
    H.det.re / G.det.re ≤ r ^ Fintype.card ι := by
  apply Contact.det_le_of_trace_le hn hg hh
  have bound := Contact.trace_nonneg hg le
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    hg.det_pos.ne'), Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.natCast_re] at bound
  exact sub_nonneg.mp bound

namespace ComplexCover.Potential

variable {κ M : Type*}

section Pointwise
variable [TopologicalSpace M] {a : ComplexCover ι κ M}
  {b v : a.Potential} {u : M → ℝ} {r : ℝ}

/-- At a contact point the gap from r times the represented form is
exactly (r−1) times the background. -/
theorem Represents.amplified_detRatio (rep : b.Represents v u)
    (hn : 0 < Fintype.card ι) (hr : 1 ≤ r) (x : M)
    (pos : (a.testForm b.metric (fun z => r * u z) (a.index x) (a.point x)).PosSemidef) :
    v.detRatio (a.testForm b.metric (fun z => r * u z)) x ≤ r ^ Fintype.card ι := by
  have hy := a.point_mem x
  apply Contact.det_le_of_smul_sub_posSemidef (G := v.metric (a.index x) (a.point x))
    hn (v.positive _ _ hy) pos
  have eq := rep.twice.testForm_affine b.metric r 0 hy
  simp only [sub_zero, testForm, rep.gram hy, add_sub_cancel] at eq
  rw [← eq, testForm, add_sub_add_right_eq_sub, Complex.coe_smul]
  simpa only [sub_smul, one_smul] using!
    (b.positive _ _ hy).posSemidef.smul (sub_nonneg.mpr hr)

end Pointwise

variable [Fintype κ] [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {b v : a.Potential} {u : M → ℝ} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Compare the envelope of r u to the original moving volume. Both
measures use the same chart volume, with no unit-mass hypothesis. -/
theorem Represents.amplified_volume (rep : b.Represents v u) (hn : 0 < Fintype.card ι)
    (solve : b.AffineMA) {r : ℝ} (hr : 1 ≤ r) :
    a.mongeAmpere ν b.metric (b.envelope (fun x => r * u x)) ≤
      ENNReal.ofReal (r ^ Fintype.card ι) • v.volume ν := by
  let f := fun x => r * u x
  have hf : a.Twice f := fun i => contDiffOn_const.mul (rep.twice i)
  exact solve.envelope_volume_le ν hf (pow_pos (zero_lt_one.trans_le hr) _)
    (rep.amplified_detRatio hn hr)

end ComplexCover.Potential
end Kahler
