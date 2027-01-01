module

public import Kahler.Parabolic.SpatialDifferenceQuotient

/-! # Pointwise limits of uniformly bounded families of spatial derivatives

We use compactness of the bounded derivative values along a common
ultrafilter, then a uniform first-order remainder estimate to identify
their limits. This avoids assuming uniform convergence of derivatives
or any a priori extra derivative of the limit function.
-/
@[expose] public section
noncomputable section
namespace Kahler.Spatial
open Set Filter
open scoped Topology

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {α K ρ : ℝ} {v x : E} {f g : E → ℝ} {k : ℕ}
  {F G : J → E → ℝ} {l : Filter J}

theorem Fits.of_convex (hc : Convex ℝ U) (hx : x ∈ U) (hy : x + ρ • v ∈ U) :
    Fits U x v ρ := by
  intro r hr
  simpa only [add_sub_cancel_left] using hc.add_smul_sub_mem hx hy hr

theorem Zero.remainder (h : Zero α U g K) (ha : 0 < α) (hk : 0 ≤ K)
    (d : ∀ z ∈ U, HasLineDerivAt ℝ f (g z) z v)
    (fit : Fits U x v ρ) (hρ : ρ ≠ 0) :
    |quotient f v ρ x - g x| ≤ K * ‖ρ • v‖ ^ α := by
  obtain ⟨r, hr, e⟩ := mean d fit hρ
  rw [e]
  refine (h.holder _ (fit r (Ioo_subset_Icc_self hr)) _ fit.start).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ ha.le) hk)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le

omit [NormedSpace ℝ E] in
theorem Zero.limit [l.NeBot] (h : ∀ᶠ i in l, Zero α U (F i) K)
    (lim : ∀ x ∈ U, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Zero α U f K where
  sup x hx := le_of_tendsto (lim x hx).abs (h.mono fun _ hi => hi.sup x hx)
  holder x hx y hy := le_of_tendsto ((lim x hx).sub (lim y hy)).abs
    (h.mono fun _ hi => hi.holder x hx y hy)

theorem derivative_limit [l.NeBot] (op : IsOpen U) (hc : Convex ℝ U)
    (ha : 0 < α) (hk : 0 ≤ K)
    (h : ∀ᶠ i in l, (∀ z ∈ U, HasLineDerivAt ℝ (F i) (G i z) z v) ∧ Zero α U (G i) K)
    (lim : ∀ x ∈ U, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hx : x ∈ U) (d : Tendsto (fun i => G i x) l (𝓝 (g x))) :
    HasLineDerivAt ℝ f (g x) x v := by
  have td : Tendsto (fun ρ : ℝ => ρ • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul, id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))).smul_const v
  have inside : ∀ᶠ ρ : ℝ in 𝓝[≠] 0, x + ρ • v ∈ U :=
    (td.const_add x).eventually (op.mem_nhds (by rwa [add_zero]))
  have small : Tendsto (fun ρ : ℝ => K * ‖ρ • v‖ ^ α) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow ha.ne', mul_zero] using
      (td.norm.rpow_const (.inr ha.le)).const_mul K
  rw [hasLineDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [inside, eventually_mem_nhdsWithin] with ρ hy hn
  have e := (((lim _ hy).sub (lim _ hx)).const_mul ρ⁻¹).sub d
  rw [Real.norm_eq_abs, smul_eq_mul]
  exact le_of_tendsto e.abs (h.mono fun _ hi =>
    hi.2.remainder ha hk hi.1 (Fits.of_convex hc hx hy) hn)

omit [NormedSpace ℝ E] in
private theorem extract (u : Ultrafilter J) (h : ∀ᶠ i in (u : Filter J), Zero α U (G i) K) :
    ∃ g : E → ℝ, ∀ x ∈ U, Tendsto (fun i => G i x) (u : Filter J) (𝓝 (g x)) := by
  have each (x : E) (hx : x ∈ U) :
      ∃ z, Tendsto (fun i => G i x) (u : Filter J) (𝓝 z) := by
    have hmem : Icc (-K) K ∈ Ultrafilter.map (fun i => G i x) u :=
      Ultrafilter.mem_map.mpr (h.mono fun _ hi => abs_le.mp (hi.sup x hx))
    obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z, hz⟩
  choose! g hg using each
  exact ⟨g, hg⟩

theorem Bound.limit [l.NeBot] (op : IsOpen U) (hc : Convex ℝ U) (ha : 0 < α) (hk : 0 ≤ K)
    (h : ∀ᶠ i in l, Bound α U K k (F i))
    (lim : ∀ x ∈ U, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Bound α U K k f := by
  induction k generalizing l F f with
  | zero => exact Zero.limit h lim
  | succ k ih =>
    refine ⟨Zero.limit (h.mono fun _ hi => hi.zero) lim, fun v hv => ?_⟩
    have step (i : J) (hi : Bound α U K (k+1) (F i)) := hi.2 v hv
    choose! G d b using step
    let u := Ultrafilter.of l
    have hu : (u : Filter J) ≤ l := Ultrafilter.of_le l
    have ev := h.filter_mono hu
    have bd := ev.mono b
    obtain ⟨g, hg⟩ := extract u (bd.mono fun _ bi => bi.zero)
    refine ⟨g, fun x hx => ?_, ih bd hg⟩
    exact derivative_limit op hc ha hk
      (ev.mono fun i hi => ⟨d i hi, (b i hi).zero⟩)
      (fun z hz => (lim z hz).mono_left hu) hx (hg x hx)

/-- One spatial derivative is gained from Schauder bounds on all small
signed quotients. The original function need only be differentiable. -/
theorem Bound.of_quotients (op : IsOpen U) (hc : Convex ℝ U) (ha : 0 < α) (hk : 0 ≤ K)
    (h : Zero α U f K) (d : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (q : ∀ v : E, ‖v‖ ≤ 1 → ∀ᶠ ρ in 𝓝[≠] (0:ℝ), Bound α U K k (quotient f v ρ)) :
    Bound α U K (k+1) f := by
  refine ⟨h, fun v hv => ⟨fun x => fderiv ℝ f x v,
    fun x hx => (d x hx).hasFDerivAt.hasLineDerivAt v, ?_⟩⟩
  exact Bound.limit op hc ha hk (q v hv) fun x hx =>
    ((d x hx).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero

end Kahler.Spatial
