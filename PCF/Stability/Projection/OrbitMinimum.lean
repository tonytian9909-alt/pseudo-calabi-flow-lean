module

public import PCF.Stability.Projection.OriginalOrbitCompact
public import Kahler.Energy.MabuchiOrbitEnergy
import Mathlib.Tactic.NormNum

/-! # Vanishing of K-energy on the normalized slice

A minimizer has zero initial dissipation along its own local flow. Move
the resulting cscK equation back to the original chart before applying
uniqueness. This avoids a global evolution or a properness hypothesis.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory NormalizedChart

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {hb : b.Smooth}

/-- Minimality is tested against normalized smooth potentials only.
There is no assumption on the automorphism group. -/
theorem GlobalReferences.minimizer_cscK (ref : GlobalReferences b hb)
    (hn : 0 < n) (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (l : State b ν) (min : ∀ k : State b ν, (Form.metric b).kEnergy l.val ≤
      (Form.metric b).kEnergy k.val) :
    ((family b ν).u l).ConstantScalar := by
  let r := a.ballRechart
  let change := rechartState ν r b
  let d := ref.data hn hd ν (by norm_num) (by norm_num)
    (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
  have eq (k : State b ν) :
      d.cover.model.mabuchi (change k) = (Form.metric b).kEnergy k.val :=
    (rechart_mabuchi ν r k).trans (((family b ν).represents k).kEnergy_eq ν).symm
  apply (rechart_cscK ν r l).mp
  have low : ∀ z, d.cover.model.mabuchi (change l) ≤ d.cover.model.mabuchi z := by
    intro z
    obtain ⟨k,rfl⟩ := change.surjective z
    rw [eq,eq]
    exact min k
  exact ⟨d.cover.model.Rbar,d.analysis.traceRicci_of_minimum low⟩

variable {G : a.Form} (h : G.LocallyKahler)
include h

/-- In Chen–Zheng Lemma 7.7 the zero-energy locus is exactly the orbit.
The reverse direction uses only nonnegativity and inverse pullback. -/
theorem kEnergy_le_zero_iff_orbit (hn : 0 < n) (crit : G.ConstantScalar)
    (ref : GlobalReferences h.potential h.smooth) (hd : h.potential.BackgroundDistance)
    (minimum : G.BermanMinimum) (rigid : G.BermanUniqueness)
    {φ : X → ℝ} (hφ : φ ∈ G.energySlice) :
    G.kEnergy φ ≤ 0 ↔ φ ∈ G.orbitSlice 0 := by
  let := hd.connected
  have pos : 0 < Fintype.card (Fin n) := by simpa using hn
  have low (z) (hz : z ∈ G.energySlice) := h.kEnergy_nonneg_of_cscK pos crit minimum hz.1
  constructor
  · intro le
    let b := h.potential
    have slice : (Form.metric b).energySlice = G.energySlice := h.energySlice_eq
    let l : State b volume := ⟨φ,by rw [← NormalizedChart.energySlice_eq,slice]; exact hφ⟩
    have cs := ref.minimizer_cscK hn hd volume l (by
      intro k
      have hk : k.val ∈ G.energySlice := by
        rw [← slice,NormalizedChart.energySlice_eq b volume]
        exact k.property
      change (Form.metric h.potential).kEnergy φ ≤ (Form.metric h.potential).kEnergy k.val
      rw [h.kEnergy_eq hφ.1,h.kEnergy_eq hk.1]
      exact le.trans (low _ hk))
    have base := (h.constantScalar_iff h (u := b) (fun _ _ hy => h.metric hy)).mp crit
    have uq := (h.bermanUniqueness (ref.poisson hn hd volume) rigid).inClass pos
    have q := (family b volume).represents l
    obtain ⟨g,pull⟩ := uq inferInstance h.smooth _ _ _ _ b.represents_self q
      (fun _ => contDiffOn_const) l.property.1 base cs
    rw [← h.orbitSlice_eq (f := 0) (fun _ => contDiffOn_const)]
    refine (b.represents_self.mem_orbitSlice_iff q).mpr ⟨slice.symm ▸ hφ,g⁻¹,?_⟩
    rwa [inv_inv]
  · rintro ⟨mem,σ,group,pull⟩
    rw [← a.aut₀_biholomorphic] at group
    obtain ⟨g,rfl⟩ := group
    exact (h.kEnergy_zero_of_pull low mem g pull).le

end PCF.Flow
