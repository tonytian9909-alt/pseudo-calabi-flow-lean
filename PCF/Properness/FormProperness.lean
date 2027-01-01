module

public import Kahler.FormProper
public import PCF.Properness.OrbitInfimum

/-! # Transferring properness of a form to the normalized scalar model

The coordinate Haar unit and the chosen local representatives disappear
from the domain, orbit distance and K-energy separately. In particular
properness is transported before constructing the flow or using any
analytic comparison theorem for the path distance.
-/
@[expose] public section
namespace PCF.Flow.NormalizedChart
open Kahler Kahler.ComplexCover MeasureTheory Set Filter

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

theorem energySlice_eq (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] :
    (Form.metric b).energySlice = potentials b ν :=
  Set.ext fun _ => Form.mem_energySlice_iff ν

theorem orbitSlice_eq (h : State b ν) :
    (Form.metric b).orbitSlice h.val = Subtype.val '' metricOrbit h := by
  have p := (family b ν).represents h
  ext g
  constructor
  · intro hg
    let k : State b ν := ⟨g, (energySlice_eq b ν) ▸ hg.1⟩
    have q := (family b ν).represents k
    exact ⟨k,(mem_metricOrbit_iff p q).mpr ((p.mem_orbitSlice_iff q).mp hg).2,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    have q := (family b ν).represents k
    exact (p.mem_orbitSlice_iff q).mpr
      ⟨(energySlice_eq b ν).symm ▸ k.property,(mem_metricOrbit_iff p q).mp hk⟩

theorem orbitDistance_eq (h : State b ν) :
    (Form.metric b).orbitDistance h.val = metricOrbitDist h := by
  rw [Form.orbitDistance,orbitSlice_eq,image_image,metricOrbitDist]
  apply congrArg sInf
  exact image_congr fun k _ =>
    b.distanceL1_eq_darvasDistance ν (darvasPoint b ν (origin b ν)) (darvasPoint b ν k)

variable (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem formProper_iff (b : a.Potential) : (Form.metric b).ProperModulo ↔ ProperEnergy b ν := by
  have en (h : State b ν) :
      (Form.metric b).kEnergy h.val = b.mabuchi ν ((family b ν).u h) h.val :=
    ((family b ν).represents h).kEnergy_eq ν
  unfold Form.ProperModulo
  rw [energySlice_eq b ν]
  constructor
  · rintro ⟨⟨L,lo⟩,escape⟩
    refine ⟨⟨L,fun h => (lo h.val h.property).trans_eq (en h)⟩,fun f hf => ?_⟩
    have lim : Tendsto (fun j => (Form.metric b).orbitDistance (f j).val) atTop atTop := by
      simpa only [orbitDistance_eq] using hf
    simpa only [en] using escape (fun j => (f j).val) (fun j => (f j).property) lim
  · rintro ⟨⟨L,lo⟩,escape⟩
    refine ⟨⟨L,fun f h => (lo ⟨f,h⟩).trans_eq (en ⟨f,h⟩).symm⟩,fun f hf lim => ?_⟩
    let z : ℕ → State b ν := fun j => ⟨f j,hf j⟩
    change Tendsto (fun j => (Form.metric b).orbitDistance (z j).val) atTop atTop at lim
    change Tendsto (fun j => (Form.metric b).kEnergy (z j).val) atTop atTop
    simp only [orbitDistance_eq] at lim
    simp only [en]
    exact escape z lim

theorem properEnergy_changeHaar (b : a.Potential) (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure] :
    ProperEnergy b ν ↔ ProperEnergy b μ :=
  (formProper_iff ν b).symm.trans (formProper_iff μ b)

/-- The metric orbit defined by pairings is exactly the infimum in
Definition 6.1 once the action on the class has been constructed. -/
theorem formOrbitDistance_eq_iInf [ConnectedSpace X]
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x)) (h : State b ν) :
    (Form.metric b).orbitDistance h.val =
      ⨅ g : a.Aut₀, (Form.metric b).distanceL1 0 (pull ν (b.aut₀Action preserves) g h).val :=
  (orbitDistance_eq h).trans (metricOrbitDist_eq_iInf_distanceL1 ν preserves h)

end PCF.Flow.NormalizedChart
