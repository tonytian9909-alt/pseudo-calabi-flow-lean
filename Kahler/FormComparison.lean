module

public import Kahler.CompactForms

/-! # Transferring an upper bound along a comparison of forms -/
@[expose] public section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder

variable {ι : Type*} {G H P : Matrix ι ι ℂ} {D L C : ℝ}

/-- If H ≤ D P and P ≤ L G, then H ≤ (D L) G. -/
theorem form_trans (hd : 0 ≤ D) (hh : ((D : ℂ) • P - H).PosSemidef)
    (hl : ((L : ℂ) • G - P).PosSemidef) :
    (((D * L : ℝ) : ℂ) • G - H).PosSemidef := by
  have h := (hl.smul (show (0 : ℂ) ≤ ↑D from Complex.nonneg_iff.mpr ⟨hd, rfl⟩)).add hh
  rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, sub_add_sub_cancel] at h

theorem form_mono (hh : ((D : ℂ) • G - H).PosSemidef) (hg : G.PosSemidef) (h : D ≤ C) :
    ((C : ℂ) • G - H).PosSemidef := by
  have add := (hg.smul (show (0 : ℂ) ≤ ↑(C-D) from Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr h, rfl⟩)).add hh
  rwa [Complex.ofReal_sub, sub_smul, sub_add_sub_cancel] at add

end Kahler.MatrixCalculus
