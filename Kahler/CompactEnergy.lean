module

public import Kahler.EnergyCutoff
public import Kahler.EnergyTruncation
public import Kahler.PairSmoothing

/-! # Ordered energy comparison with compactly supported difference

Use a fixed cutoff before taking the three weighted limits. Locality
on the open complement of the compact set removes it afterwards.
Neither total mass nor boundary convergence of the smooth measures
is asserted.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter LocalMixed
open scoped Topology ContDiff ComplexOrder

variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {u v χ : D → ℝ} {K : Set D}

private theorem remove_cutoff (bt : LocalBedfordTaylor m) (op : IsOpen D)
    (ma : LocalOperator D MA) (pu : boundedPSH D u) (pv : boundedPSH D v)
    [IsFiniteMeasure (MA u)] [IsFiniteMeasure (MA v)]
    (ck : IsCompact K) (eq : ∀ x, x ∉ K → u x = v x)
    (meas : Measurable χ) (bd : ∀ x, χ x ∈ Icc (0:ℝ) 1) (one : ∀ x ∈ K, χ x = 1)
    (bounds :
      let A := ∫ x, χ x * u x ∂MA u
      let B := ∫ x, χ x * v x ∂MA v
      let C := ∫ x, χ x * v x ∂MA u
      0 ≤ B - A ∧ B - A ≤ ((m:ℝ)+1) * (C - A)) : Comparison MA m u v := by
  have same := ma.restrict_eq_of_sub_const bt op pu pv ck.isClosed.isOpen_compl
    (c := 0) (fun x hx => by simp only [sub_zero,eq x hx])
  have a := pu.integrable (MA u)
  have b := pv.integrable (MA v)
  have c := pv.integrable (MA u)
  have co : EqOn v u Kᶜ := fun x hx => (eq x hx).symm
  dsimp only at bounds
  rw [integral_cutoff_sub ck.measurableSet b a same co meas bd one,
    integral_cutoff_sub ck.measurableSet c a rfl co meas bd one,← integral_sub c a] at bounds
  refine ⟨a,b,c,?_,?_⟩
  · rw [energy,energy,integral_neg,integral_neg]
    exact neg_le_neg (sub_nonneg.mp bounds.1)
  rw [energy,energy,integral_neg,integral_neg,neg_sub_neg]
  exact bounds.2

theorem compact_energy_comparison (bt : LocalBedfordTaylor m) (weighted : WeightedBedfordTaylor m)
    (op : IsOpen D) (ma : LocalOperator D MA) : CompactEnergyComparison D MA := by
  intro u v pu pv ord fu fv K ck eq
  have kd : Subtype.val '' K ⊆ D := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have comp := ck.image continuous_subtypeVal
  obtain ⟨H,ch,kh,hd⟩ := exists_compact_between comp op kd
  obtain ⟨L,cl,hl,ld⟩ := exists_compact_between ch op hd
  obtain ⟨χ,sm,cp,fit,bound,one⟩ := exists_energy_cutoff ch isOpen_interior hl
  obtain ⟨f,g,ok,lim⟩ := smooth_ordered_pair op pu pv ord comp ch cl kh ld
    (fun x hx => eq x (fun e => hx (mem_image_of_mem _ e)))
  have sf (j) : ContDiff ℝ ∞ (f j) ∧ ∀ x ∈ interior L, (form (f j) x).PosDef :=
    ⟨(ok j).1,(ok j).2.2.2.2.1⟩
  have sg (j) : ContDiff ℝ ∞ (g j) ∧ ∀ x ∈ interior L, (form (g j) x).PosDef :=
    ⟨(ok j).2.1,(ok j).2.2.2.2.2⟩
  have lf := fun x (hx : x ∈ interior L) => (lim x (interior_subset hx)).1
  have lg := fun x (hx : x ∈ interior L) => (lim x (interior_subset hx)).2
  have inside := interior_subset.trans ld
  have mu := ma u pu.1 pu.2
  have mv := ma v pv.1 pv.2
  have a := weighted.interior_pairing isOpen_interior inside pu pu mu sf sf lf lf sm cp fit
  have b := weighted.interior_pairing isOpen_interior inside pv pv mv sg sg lg lg sm cp fit
  have c := weighted.interior_pairing isOpen_interior inside pu pv mu sf sg lf lg sm cp fit
  refine remove_cutoff bt op ma pu pv ck eq (χ := fun x => χ x)
    (sm.continuous.comp continuous_subtypeVal).measurable (fun _ => bound _)
    (fun x hx => one x (interior_subset (kh (mem_image_of_mem _ hx)))) ?_
  refine EnergySegment.of_pairing_limits a b c (Eventually.of_forall fun j => ?_)
  exact strict_energy_cutoff isOpen_interior (cl.isBounded.subset interior_subset)
    (sf j).1 (sg j).1 (sf j).2 (sg j).2 (ok j).2.2.1 ch hl (ok j).2.2.2.1 sm.continuous fit bound one

end Kahler.InverseCapacity
