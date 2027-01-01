module

public import Kahler.RelativeSupPSH

/-! # Bounded plurisubharmonic envelopes

A bounded upper semicontinuous obstacle admits a greatest bounded PSH
minorant. Indeed the obstacle itself is a majorant of the raw supremum,
so upper regularization leaves the pointwise constraint intact. This
covers a pair of obstacles by taking their pointwise minimum.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}

/-- The obstacle need not itself be PSH. -/
theorem exists_psh_envelope (op : IsOpen Ω) {w : Ω → ℝ}
    (usc : UpperSemicontinuous w) {C : ℝ} (bd : ∀ x, |w x| ≤ C) :
    ∃ P, IsGreatest {u | boundedPSH Ω u ∧ u ≤ w} P := by
  let S (x : Ω) := {r | ∃ u, boundedPSH Ω u ∧ u ≤ w ∧ u x = r}
  let f (x : Ω) := sSup (S x)
  have low : (fun _ => -C) ≤ w := fun x => (abs_le.mp (bd x)).1
  have nonempty (x : Ω) : (S x).Nonempty := ⟨-C,_,boundedPSH_const Ω _,low,rfl⟩
  have bound (x : Ω) : w x ∈ upperBounds (S x) := by
    rintro _ ⟨u,_,le,rfl⟩
    exact le x
  have major : f ≤ w := fun x => csSup_le (nonempty x) (bound x)
  have le {u : Ω → ℝ} (p : boundedPSH Ω u) (sub : u ≤ w) : u ≤ f :=
    fun x => le_csSup ⟨_,bound x⟩ ⟨u,p,sub,rfl⟩
  obtain ⟨P,reg⟩ := exists_upperRegularization_of_majorant usc major
  have top := reg.least _ usc major
  have floor := (le (boundedPSH_const Ω _) low).trans reg.major
  have bounded (x : Ω) : |P x| ≤ C :=
    abs_le.mpr ⟨floor x,(top x).trans (abs_le.mp (bd x)).2⟩
  refine ⟨P,⟨⟨reg.psh_of_minorants op bounded ?_,C,bounded⟩,top⟩,
    fun _ hu => (le hu.1 hu.2).trans reg.major⟩
  intro x a h
  refine csSup_le (nonempty x) ?_
  rintro _ ⟨u,p,sub,rfl⟩
  exact h u p (le p sub)

/-- The two-obstacle envelope in Claim 5.18, on any open domain. -/
theorem exists_double_envelope (op : IsOpen Ω) {u v : Ω → ℝ}
    (hu : boundedPSH Ω u) (hv : boundedPSH Ω v) :
    ∃ P, IsGreatest {f | boundedPSH Ω f ∧ f ≤ u ∧ f ≤ v} P := by
  obtain ⟨pu,A,bu⟩ := hu
  obtain ⟨pv,B,bv⟩ := hv
  have bound (x : Ω) : |(u ⊓ v) x| ≤ max A B := by
    obtain ⟨lu,ru⟩ := abs_le.mp (bu x)
    obtain ⟨lv,_⟩ := abs_le.mp (bv x)
    exact abs_le.mpr ⟨le_min ((neg_le_neg (le_max_left A B)).trans lu)
      ((neg_le_neg (le_max_right A B)).trans lv),
      (min_le_left _ _).trans (ru.trans (le_max_left _ _))⟩
  simpa only [le_inf_iff] using exists_psh_envelope op (w := u ⊓ v) (pu.1.inf pv.1) bound

end Kahler.InverseCapacity
