module

public import Kahler.SmoothBranch

/-! # Lifting regularity along an injective local diffeomorphism

The data may be given on an arbitrary parameter set, including its
boundary. Local inverses are constructed in the ambient target space,
so the lift need not be known to be continuous beforehand.
-/
@[expose] public section
namespace Kahler
open Filter Function Set
open scoped Topology ContDiff

variable {A B T : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {p : A → B} {U : Set A} {φ : T → A} {f : T → B} {I : Set T} {n : WithTop ℕ∞}

/-- If a smooth map has a bijective derivative and is injective on an
open set, every lift into that set inherits the regularity of its data. -/
theorem contDiffOn_lift (op : IsOpen U) (inj : InjOn p U) (smooth : ContDiffOn ℝ ∞ p U)
    (inv : ∀ x ∈ U, Bijective (fderiv ℝ p x)) (into : MapsTo φ I U)
    (eq : EqOn (p ∘ φ) f I) (hf : ContDiffOn ℝ n f I) (hn : n ≤ ∞) :
    ContDiffOn ℝ n φ I := by
  intro t ht
  have dp := smooth.contDiffAt (op.mem_nhds (into ht))
  obtain ⟨q, value, dq, right⟩ := SmoothBranch.lift (data := id) (x := f t) dp
    (dp.differentiableAt (by simp)).hasFDerivAt (inv _ (into ht)) (eq ht) contDiffAt_id
  have near : ∀ᶠ y in 𝓝 (f t), q y ∈ U :=
    dq.continuousAt.eventually (op.eventually_mem (value.symm ▸ into ht))
  refine ((dq.of_le hn).comp_contDiffWithinAt t (hf t ht)).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    (hf t ht).continuousWithinAt.tendsto.eventually (near.and right)] with s hs h
  exact inj (into hs) h.1 ((eq hs).trans h.2.symm)

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

/-- A continuous family in one level set of a smooth residual is smooth
at the base point if the partial derivative there is invertible. -/
theorem SmoothBranch.smooth_level {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a₀ : A} {Φ : A × X → Y} {D : X →L[ℝ] Y} {y : Y} {z : A → X}
    (reg : ContDiffAt ℝ ∞ Φ (a₀,z a₀)) (d : HasFDerivAt (fun v => Φ (a₀,v)) D (z a₀))
    (inv : Bijective D) (ct : ContinuousAt z a₀) (eq : ∀ᶠ a in 𝓝 a₀, Φ (a,z a) = y) :
    ContDiffAt ℝ ∞ z a₀ := by
  have df := (reg.differentiableAt (by simp)).hasFDerivAt
  have ds := df.comp (z a₀) ((hasFDerivAt_const a₀ (z a₀)).prodMk (hasFDerivAt_id (z a₀)))
  have bij : Bijective (fun v : X => fderiv ℝ Φ (a₀,z a₀) (0,v)) := by
    rw [d.unique ds] at inv
    exact inv
  let F := fun p : A × X => (p.1,Φ p)
  have smooth : ContDiffAt ℝ ∞ F (a₀,z a₀) := contDiffAt_fst.prodMk reg
  have b := Kahler.SmoothBranch.triangular _ bij
  let e := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr b.1)
    (LinearMap.range_eq_top.mpr b.2)
  have de : HasFDerivAt F (e : A × X →L[ℝ] A × Y) (a₀,z a₀) := hasFDerivAt_fst.prodMk df
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := smooth.localInverse de hn
  have dg : ContDiffAt ℝ ∞ g (a₀,y) := by
    rw [← eq.self_of_nhds]
    exact smooth.to_localInverse de hn
  have reg' : ContDiffAt ℝ ∞ (fun a : A => g (a,y)) a₀ :=
    dg.comp a₀ (f := fun a => (a,y)) (contDiffAt_id.prodMk contDiffAt_const)
  apply reg'.snd.congr_of_eventuallyEq
  have near : Tendsto (fun a => (a,z a)) (𝓝 a₀) (𝓝 (a₀,z a₀)) :=
    continuousAt_id.prodMk_nhds ct
  filter_upwards [eq, near.eventually (smooth.hasStrictFDerivAt de hn).eventually_left_inverse]
    with a ha hi
  rw [← ha]
  exact (congrArg Prod.snd hi).symm

end
end Kahler
