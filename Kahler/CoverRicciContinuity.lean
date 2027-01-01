module

public import Kahler.Energy.CoverAubinDensity

/-! # Continuity of the Ricci density and its trace

Restrict the joint segment estimate to a single metric. Dividing by its
positive volume ratio gives continuity of the unweighted trace.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

theorem continuous_ricciDensity (b u : a.Potential) : Continuous (b.ricciDensity u) := by
  have c := (b.ricciDensity_segment u u).comp_continuous
    (continuous_const.prodMk (continuous_id : Continuous (id : M → M)))
    (fun x => ⟨left_mem_Icc.mpr zero_le_one, mem_univ _⟩)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, segment_zero] using c

theorem continuous_traceRicci (b u : a.Potential) :
    Continuous (fun x => (b.frame u x).traceRicci) := by
  have c := (b.continuous_ricciDensity u).div (b.continuous_ratio u).rexp
    (fun _ => (Real.exp_pos _).ne')
  exact c.congr fun x => mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

end Kahler.ComplexCover.Potential
