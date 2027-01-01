module

public import Kahler.RicciBalls
public import Kahler.Heat.HeatPath
import Kahler.Heat.HeatLinearity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing scale in the positive-solution Harnack inequality

Li–Yau, Acta Math. 156 (1986), Theorem 2.3, pp. 168–169, with α = 2
on a closed manifold. We use the original metric and Riemannian times
s/4 and s/2. The Ricci and distance terms are scaled separately.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Filter
open scoped Topology ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {C D s : ℝ}

def harnackFactor (m : ℕ) (K t₁ t₂ d : ℝ) :=
  (t₂ / t₁)^m * Real.exp (((m:ℝ) * 2 / Real.sqrt 2) * K * (t₂-t₁) + d^2 / (2 * (t₂-t₁)))

/-- External input for positive solutions only. The real dimension is 2n. -/
def Potential.LiYauAt (k : a.Potential) : Prop :=
  k.MetricRegular ∞ → ∀ K : ℝ, 0 ≤ K → k.RealRicciLower K →
    ∀ u : ℝ → C(X, ℝ), k.HeatEvolution u → (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x) →
    ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → ∀ x y,
      u t₁ x ≤ harnackFactor (2 * Fintype.card ι) K t₁ t₂ (k.pathDistance x y) * u t₂ y

def LiYau (a : ComplexCover ι κ X) : Prop :=
  CompactSpace X → ConnectedSpace X → 0 < Fintype.card ι →
    ∀ k : a.Potential, k.LiYauAt

def scaledFactor (m : ℕ) (C D : ℝ) :=
  (2:ℝ)^m * Real.exp (((m:ℝ) * 2 / Real.sqrt 2) * C / 4 + 2 * D^2)

theorem scaledFactor_pos (m : ℕ) (C D : ℝ) : 0 < scaledFactor m C D := by
  unfold scaledFactor
  positivity

theorem harnackFactor_le (m : ℕ) (C : ℝ) (hs : 0 < s) {d : ℝ}
    (hd : 0 ≤ d) (hr : d / Real.sqrt s ≤ D) :
    harnackFactor m (C / s) (s/4) (s/2) d ≤ scaledFactor m C D := by
  have sq := pow_le_pow_left₀ (div_nonneg hd (Real.sqrt_nonneg s)) hr 2
  rw [div_pow, Real.sq_sqrt hs.le] at sq
  unfold harnackFactor scaledFactor
  rw [show s/2 / (s/4) = 2 by field_simp; norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [show s/2 - s/4 = s/4 by ring, mul_assoc _ (C / s),
    show C / s * (s/4) = C / 4 by field_simp, ← mul_div_assoc,
    show d^2 / (2 * (s / 4)) = 2 * (d^2 / s) by field_simp; ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sq zero_le_two)

theorem Potential.LiYauAt.rescale (ext : k.LiYauAt)
    (conn : ConnectedSpace X)
    (hk : k.MetricRegular ∞) (hc : 0 ≤ C) (hs : 0 < s) (ric : k.RicciLower (C/s))
    {u : ℝ → C(X, ℝ)} (h : k.HeatEvolution u) (nonneg : ∀ t, 0 < t → ∀ x, 0 ≤ u t x)
    {x y : X} (hr : k.chartDistance x y / Real.sqrt s ≤ D) :
    u (s/4) x ≤ scaledFactor (2 * Fintype.card ι) C D * u (s/2) y := by
  let M := scaledFactor (2 * Fintype.card ι) C D
  have hm : 0 < M := scaledFactor_pos _ _ _
  have bound := harnackFactor_le (2 * Fintype.card ι) C hs
    (Chain.distance_nonneg k.step x y) hr
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  let c := ε / M
  have hp : 0 < c := div_pos he hm
  have pos (t : ℝ) (ht : 0 < t) (z : X) : 0 < u t z + c :=
    add_pos_of_nonneg_of_pos (nonneg t ht z) hp
  have pair := ext hk _ (div_nonneg hc hs.le) ric.intrinsic _
    (h.add (Potential.HeatEvolution.const k c)) pos (s/4) (s/2) (by positivity) (by linarith) x y
  let := conn
  rw [k.pathDistance_eq k.linked] at pair
  have p : u (s/4) x + c ≤ M * (u (s/2) y + c) :=
    pair.trans (mul_le_mul_of_nonneg_right bound (pos _ (by positivity) y).le)
  rw [mul_add,show M*c = ε from mul_div_cancel₀ _ hm.ne'] at p
  exact (le_add_of_nonneg_right hp.le).trans p

theorem LiYau.rescale [CompactSpace X] (ext : a.LiYau)
    (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι)
    (hk : k.MetricRegular ∞) (hc : 0 ≤ C) (hs : 0 < s) (ric : k.RicciLower (C/s))
    {u : ℝ → C(X, ℝ)} (h : k.HeatEvolution u) (nonneg : ∀ t, 0 < t → ∀ x, 0 ≤ u t x)
    {x y : X} (hr : k.chartDistance x y / Real.sqrt s ≤ D) :
    u (s/4) x ≤ scaledFactor (2 * Fintype.card ι) C D * u (s/2) y :=
  (ext inferInstance conn hn k).rescale conn hk hc hs ric h nonneg hr

end Kahler.ComplexCover
