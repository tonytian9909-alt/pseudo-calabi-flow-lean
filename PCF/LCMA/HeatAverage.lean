module

public import PCF.LCMA.BallComparison
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paired heat averages in Tian–Zheng, Claims 5.5 and 5.6

A Markov operator acts on continuous real functions. The half-time and
full-time operators need only satisfy the indicated Harnack comparison.
The truncated barriers are divided by their height. Thus the centre
bound and the one-step error are C_G/A and C₁/A, respectively.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA

/-- A positive linear operator preserving constants. The composition
order below matters when the averaging scale changes. -/
structure Markov (X : Type*) [TopologicalSpace X] where
  op : C(X, ℝ) →ₚ[ℝ] C(X, ℝ)
  unit : op 1 = 1

variable {X : Type*} [TopologicalSpace X]

namespace Markov

def comp (Q P : Markov X) : Markov X where
  op := Q.op.comp P.op
  unit := by change Q.op (P.op 1) = 1; rw [P.unit, Q.unit]

/-- Qⱼ in Definition 5.4, with Q₀ the identity. -/
def chain (P : ℝ → Markov X) (s : ℝ) : ℕ → Markov X
  | 0 => ⟨PositiveLinearMap.id ℝ C(X, ℝ), rfl⟩
  | j+1 => (chain P s j).comp (P (2^j * s))

variable (P : Markov X) (u : C(X, ℝ))

theorem mono {f h : C(X, ℝ)} (le : ∀ x, f x ≤ h x) (x : X) : P.op f x ≤ P.op h x :=
  ContinuousMap.le_def.mp (OrderHomClass.mono P.op (ContinuousMap.le_def.mpr le)) x

theorem nonneg (h : ∀ x, 0 ≤ u x) (x : X) : 0 ≤ P.op u x := by
  simpa using P.mono (f := 0) (h := u) h x

theorem add_error {f h : C(X, ℝ)} {c : ℝ} (le : ∀ x, f x ≤ h x + c) (x : X) :
    P.op f x ≤ P.op h x + c := by
  have b := P.mono (f := f) (h := h + c • 1) (fun y => by simpa using le y) x
  simpa only [map_add, map_smul, P.unit, add_apply, smul_apply,
    one_apply, smul_eq_mul, mul_one] using b

/-- The mean squared displacement around u(z), viewed as a function of z. -/
def displacement := P.op (u ^ 2) - (2 : ℝ) • (u * P.op u) + u ^ 2

theorem shift_square (b : ℝ) (z : X) :
    P.op ((u - b • 1)^2) z = P.op (u^2) z - 2*b*P.op u z + b^2 := by
  have e : (u - b • 1)^2 = u^2 - (2*b) • u + (b^2) • 1 := by
    ext
    simp
    ring
  rw [e, map_add, map_sub, map_smul, map_smul, P.unit]
  simp

theorem displacement_eq (z : X) :
    P.displacement u z = P.op ((u - u z • 1)^2) z := by
  rw [P.shift_square]
  simp only [displacement, add_apply, sub_apply,
    smul_apply, mul_apply, pow_apply, smul_eq_mul,
    mul_assoc]

theorem displacement_nonneg (z : X) : 0 ≤ P.displacement u z := by
  rw [P.displacement_eq]
  exact P.nonneg _ (fun y => by rw [pow_apply]; exact sq_nonneg _) z

/-- Jensen for squares follows from positivity of the square about the mean. -/
theorem jensen (z : X) : P.op u z ^ 2 ≤ P.op (u ^ 2) z := by
  have h := P.nonneg ((u - P.op u z • 1)^2)
    (fun y => by rw [pow_apply]; exact sq_nonneg _) z
  rw [P.shift_square] at h
  linarith only [h]

def cutoff (f : C(X, ℝ)) := (1 - f)^2

/-- The identity (5.3). -/
theorem cutoff_change (z : X) :
    P.op (cutoff u) z - cutoff u z =
      P.displacement u z - 2 * (1 - u z) * (P.op u z - u z) := by
  have e : cutoff u = (u - (1 : ℝ) • 1)^2 := by
    rw [one_smul, cutoff, sub_sq_comm]
  rw [e, P.shift_square, P.displacement_eq, P.shift_square]
  simp
  ring

theorem cutoff_range (hu : ∀ y, 0 ≤ u y ∧ u y ≤ 1) (x : X) :
    0 ≤ P.op (cutoff u) x ∧ P.op (cutoff u) x ≤ 1 := by
  refine ⟨P.nonneg _ (fun y => by rw [cutoff, pow_apply]; exact sq_nonneg _) x, ?_⟩
  have h : ∀ y, cutoff u y ≤ (1 : C(X, ℝ)) y := by
    intro y
    simp only [cutoff, pow_apply, sub_apply, one_apply]
    exact pow_le_one₀ (sub_nonneg.mpr (hu y).2) (sub_le_self 1 (hu y).1)
  simpa only [P.unit, one_apply] using P.mono h x

/-- Claim 5.6 after averaging by any Markov operator Q. The identity
operator gives the unaveraged assertion. -/
theorem cutoff_gain (Q : Markov X) (hu : ∀ y, 0 ≤ u y ∧ u y ≤ 1) {e : ℝ}
    (he : 0 ≤ e) (step : ∀ y, P.op u y ≤ u y + e) (x : X) :
    Q.op (cutoff u) x + Q.op (P.displacement u) x - 2*e ≤ Q.op (P.op (cutoff u)) x := by
  have b : ∀ y, (cutoff u + P.displacement u) y ≤ P.op (cutoff u) y + 2*e := by
    intro y
    rw [add_apply]
    have err := mul_le_mul_of_nonneg_left (step y) (sub_nonneg.mpr (hu y).2)
    linarith only [P.cutoff_change u y, err, mul_nonneg (hu y).1 he]
  have h := Q.add_error b x
  rw [map_add, add_apply] at h
  linarith only [h]

end Markov

/-- The normalized form of (3.61) and the upper drift of Claim 3.24
at heat time one. In Claim 3.25 the averaging scale may exceed r.
Choosing T ≤ 1/2 keeps the entire drift range within a ≤ 1. -/
structure HeatBarrier (dist : ℝ → X → X → ℝ) (P : ℝ → Markov X) (A T : ℝ) where
  pos : 0 < A
  u : ℝ → X → C(X, ℝ)
  d : ℝ
  e : ℝ
  error : 0 ≤ e
  range : ∀ r, 0 < r → r ≤ T → ∀ q z, 0 ≤ u r q z ∧ u r q z ≤ 1
  lower : ∀ r, 0 < r → r ≤ T → ∀ q z, min (dist r q z) A ≤ A * u r q z
  center : ∀ r, 0 < r → r ≤ T → ∀ q, u r q q ≤ d
  drift : ∀ r, 0 < r → r ≤ T → ∀ a, 0 < a → a ≤ 2*r → ∀ q z,
    (P a).op (u r q) z ≤ u r q z + e * (a / r)

/-- The portion of the Li–Yau estimate (3.59) comparing times 1/2 and 1. -/
def HeatHarnack (dist : ℝ → X → X → ℝ) (half P : ℝ → Markov X) (T D H : ℝ) : Prop :=
  ∀ r, 0 < r → r ≤ T → ∀ x z, dist r x z ≤ D → ∀ f : C(X, ℝ), (∀ w, 0 ≤ f w) →
    (half r).op f x ≤ H * (P r).op f z

/-- The two triangle estimates used at a fixed scale. -/
structure HeatDistance (dist : ℝ → X → X → ℝ) (T : ℝ) : Prop where
  diag : ∀ r, 0 < r → r ≤ T → ∀ x, dist r x x = 0
  symm : ∀ r, 0 < r → r ≤ T → ∀ x y, dist r x y = dist r y x
  triangle : ∀ r, 0 < r → r ≤ T → ∀ x y z, dist r x z ≤ dist r x y + dist r y z

variable {dist : ℝ → X → X → ℝ} {P half : ℝ → Markov X}
  {A T R C g K H r s t : ℝ}

omit [TopologicalSpace X] in
theorem HeatDistance.shrink {S : ℝ}
    (h : HeatDistance dist T) (hs : S ≤ T) : HeatDistance dist S where
  diag r hr hi := h.diag r hr (hi.trans hs)
  symm r hr hi := h.symm r hr (hi.trans hs)
  triangle r hr hi := h.triangle r hr (hi.trans hs)

namespace HeatBarrier
open Markov

variable (b : HeatBarrier dist P A T)

theorem center_nonneg [Nonempty X] (ht : 0 < T) : 0 ≤ b.d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (b.range T ht le_rfl x x).1.trans (b.center T ht le_rfl x)

theorem separated (hd : HeatDistance dist T) (ht : 0 < t) (htT : t ≤ T)
    {x y : X} (far : A ≤ dist t x y) (z : X) : 1 ≤ b.u t x z + b.u t y z := by
  have sum := hd.triangle t ht htT x z y
  rw [hd.symm t ht htT z y] at sum
  have lower (p : X) := b.lower t ht htT p z
  have high (p : X) (h : A ≤ dist t p z) : 1 ≤ b.u t p z := by
    apply le_of_mul_le_mul_left _ b.pos
    simpa only [mul_one, min_eq_right h] using (lower p)
  rcases le_total A (dist t x z) with hx|hx
  · exact (high x hx).trans (le_add_of_nonneg_right (b.range t ht htT y z).1)
  rcases le_total A (dist t y z) with hy|hy
  · exact (high y hy).trans (le_add_of_nonneg_left (b.range t ht htT x z).1)
  apply le_of_mul_le_mul_left _ b.pos
  rw [mul_one, mul_add]
  refine (far.trans sum).trans ?_
  simpa only [min_eq_left hx, min_eq_left hy] using add_le_add (lower x) (lower y)

/-- One of the two half-time averages is large. The chosen endpoint
may depend on the operator. -/
theorem endpoint (hd : HeatDistance dist T) (ht : 0 < t) (htT : t ≤ T)
    {x y : X} (far : A ≤ dist t x y) (S : Markov X) :
    ∃ q, (q = x ∨ q = y) ∧ 1/2 ≤ S.op (b.u t q) x := by
  have cmp := S.mono (f := 1) (h := b.u t x + b.u t y) (b.separated hd ht htT far) x
  rw [S.unit, one_apply, map_add, add_apply] at cmp
  rcases le_total (1/2) (S.op (b.u t x) x) with h|h
  · exact ⟨x,.inl rfl,h⟩
  · exact ⟨y,.inr rfl,by linarith only [cmp,h]⟩

/-- Claim 3.25 with a bound c on the ratio s/r. The barrier only needs
to exist at scale r. Geometry and Harnack extend to the scale s. -/
theorem rough_of_ratio {S c : ℝ} (hd : HeatDistance dist S) (hT : T ≤ S)
    (hr : 0 < r) (hrT : r ≤ T) (hs : 0 < s) (hsS : s ≤ S) (hsr : s ≤ c*r) (hc : c ≤ 2)
    (har : HeatHarnack dist half P S R H) (hH : 0 ≤ H)
    (small : H * (b.d + b.e * c) < 1/2)
    {x y : X} (close : dist s x y < R) : dist r x y < A := by
  by_contra! far
  obtain ⟨q,hq,high⟩ := b.endpoint (hd.shrink hT) hr hrT far (half s)
  have hR : 0 < R := by
    have d := hd.triangle s hs hsS x y x
    rw [hd.diag s hs hsS, hd.symm s hs hsS y x] at d
    linarith only [d,close]
  have near : dist s x q ≤ R := by
    rcases hq with rfl|rfl
    · rw [hd.diag s hs hsS]; exact hR.le
    · exact close.le
  have fit := hsr.trans (mul_le_mul_of_nonneg_right hc hr.le)
  have drift := (b.drift r hr hrT s hs fit q q).trans (add_le_add (b.center r hr hrT q)
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hsr) b.error))
  have cmp := har s hs hsS x q near (b.u r q) (fun z => (b.range r hr hrT q z).1)
  exact small.not_ge (high.trans (cmp.trans (mul_le_mul_of_nonneg_left drift hH)))

/-- Claim 3.25 in the range s ≤ r used in (5.1). The barrier here
is the one at the larger truncation height K(R). -/
theorem rough (hd : HeatDistance dist T) (hr : 0 < r) (hrT : r ≤ T)
    (hs : 0 < s) (hsr : s ≤ r) (har : HeatHarnack dist half P T R H)
    (hH : 0 ≤ H) (small : H * (b.d + b.e) < 1/2)
    {x y : X} (close : dist s x y < R) : dist r x y < A :=
  b.rough_of_ratio (c := 1) hd le_rfl hr hrT hs (hsr.trans hrT)
    (by simpa only [one_mul] using hsr) (by norm_num) har hH
    (by simpa only [mul_one] using small) close

/-- The geometric sum of all earlier drifts is bounded by the error
at scale 2^j s. Qⱼ acts on the same barrier throughout this induction. -/
theorem chain_drift (hs : 0 < s) (hr : 0 < r) (hrT : r ≤ T) (j : ℕ)
    (fits : 2^j * s ≤ r) (q z : X) :
    (chain P s j).op (b.u r q) z ≤ b.u r q z + b.e * (2^j * s / r) := by
  induction j with
  | zero =>
    change b.u r q z ≤ _
    exact le_add_of_nonneg_right (mul_nonneg b.error (by positivity))
  | succ j ih =>
    rw [pow_succ', mul_assoc] at fits ⊢
    have fit : 2^j * s ≤ r := by linarith only [fits, hr]
    have step := (chain P s j).add_error
      (b.drift r hr hrT (2^j*s) (by positivity) (by linarith only [fit, hr]) q) z
    change (chain P s j).op ((P (2^j * s)).op (b.u r q)) z ≤ _
    rw [mul_div_assoc 2]
    linarith only [step, ih fit]

theorem chain_center (hs : 0 < s) (hr : 0 < r) (hrT : r ≤ T) (j : ℕ)
    (fits : 2^j * s ≤ r) (q : X) : (chain P s j).op (b.u r q) q ≤ b.d + b.e :=
  (b.chain_drift hs hr hrT j fits q q).trans (add_le_add (b.center r hr hrT q)
    (mul_le_of_le_one_right b.error ((div_le_one hr).mpr fits)))

end HeatBarrier

namespace Markov

/-- Claim 5.5 with an arbitrary localization v. Jensen is only used
where the Harnack comparison is available. Elsewhere v ≥ 1 suffices. -/
theorem localized_displacement (S P Q : Markov X) (u v : C(X, ℝ)) {x q : X}
    (high : 1/2 ≤ S.op u x) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z)
    (small : Q.op u q ≤ 1/16) (localize : Q.op v q ≤ 1/16)
    (hH : 0 < H) (har : ∀ z, v z < 1 → ∀ f : C(X, ℝ), (∀ w, 0 ≤ f w) →
      S.op f x ≤ H * P.op f z) :
    1/8 ≤ H * Q.op (P.displacement u) q := by
  have pt : ∀ z, ((1/4 : ℝ) • (1 : C(X, ℝ))) z ≤
      (u + (1/4 : ℝ) • v + H • P.displacement u) z := by
    intro z
    simp only [smul_apply, smul_eq_mul, one_apply, add_apply, mul_one]
    rcases lt_or_ge (v z) 1 with inside|outside
    · have j := S.jensen (u - u z • 1) x
      have e : S.op (u - u z • 1) x = S.op u x - u z := by
        rw [map_sub, map_smul, S.unit]
        simp
      rw [e] at j
      have cmp := j.trans (har z inside _ (fun _ => by rw [pow_apply]; exact sq_nonneg _))
      rw [P.displacement_eq]
      linarith only [cmp, high, hv z, sq_nonneg (S.op u x - u z - 1/2)]
    · linarith only [outside, hu z, mul_nonneg hH.le (P.displacement_nonneg u z)]
  have h := Q.mono pt q
  simp only [map_smul, map_add, Q.unit, smul_apply, smul_eq_mul, one_apply, add_apply] at h
  linarith only [h, small, localize]

end Markov

/-- Common averaging operators and constants at all admissible scales.
The rough comparison can be supplied by HeatBarrier.rough at height K.
The second Harnack constant covers the larger radius K + A. -/
structure HeatSystem (dist : ℝ → X → X → ℝ) (A R T g C : ℝ) where
  geometry : HeatDistance dist T
  P : ℝ → Markov X
  half : ℝ → Markov X
  barrier : HeatBarrier dist P A T
  K : ℝ
  H : ℝ
  radius : 0 ≤ K
  positive : 0 < H
  rough : ∀ s, 0 < s → ∀ r, s ≤ r → r ≤ T → ∀ x y, dist s x y < R → dist r x y ≤ K
  harnack : HeatHarnack dist half P T (K + A) H
  small : barrier.d + barrier.e ≤ 1/16
  reward : H * g ≤ 1/8
  loss : 4 * barrier.e ≤ C

namespace HeatSystem
open Markov

variable (p : HeatSystem dist A R T g C)

/-- Claim 5.5. The same endpoint is used for the two centre bounds,
at the final scale t and at the current scale r. -/
theorem endpoint_gain (ht : 0 < t) (htT : t ≤ T) (hs : 0 < s)
    {x y : X} (close : dist s x y < R) (far : A ≤ dist t x y) (j : ℕ)
    (fits : 2^j * s ≤ t) :
    ∃ q, (q = x ∨ q = y) ∧
      g ≤ (chain p.P s j).op ((p.P (2^j*s)).displacement (p.barrier.u t q)) q := by
  let r := (2 : ℝ)^j * s
  have sr : s ≤ r := le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
  have hr := hs.trans_le sr
  have hrT : r ≤ T := fits.trans htT
  obtain ⟨q,hq,high⟩ := p.barrier.endpoint p.geometry ht htT far (p.half r)
  have near : dist r x q ≤ p.K := by
    rcases hq with eq|eq
    · rw [eq, p.geometry.diag r hr hrT]; exact p.radius
    · rw [eq]; exact p.rough s hs r sr hrT x y close
  refine ⟨q,hq,le_of_mul_le_mul_left (p.reward.trans ?_) p.positive⟩
  refine localized_displacement (p.half r) (p.P r) (chain p.P s j)
    (p.barrier.u t q) (p.barrier.u r q) high
    (fun z => (p.barrier.range t ht htT q z).1) (fun z => (p.barrier.range r hr hrT q z).1)
    ((p.barrier.chain_center hs ht htT j fits q).trans p.small)
    ((p.barrier.chain_center hs hr hrT j le_rfl q).trans p.small) p.positive ?_
  intro z hz
  have inside : dist r q z ≤ A := by
    by_contra! gt
    have le := p.barrier.lower r hr hrT q z
    rw [min_eq_right gt.le] at le
    exact (mul_lt_of_lt_one_right p.barrier.pos hz).not_ge le
  exact p.harnack r hr hrT x z
    ((p.geometry.triangle r hr hrT x q z).trans (add_le_add near inside))

/-- One term of the two-point sum in Definition 5.7. -/
def term (s t : ℝ) (q : X) (j : ℕ) :=
  (chain p.P s j).op (cutoff (p.barrier.u t q)) q

theorem term_gain (ht : 0 < t) (htT : t ≤ T) (hs : 0 < s)
    (q : X) (j : ℕ) (fits : 2^j * s ≤ t) :
    p.term s t q j + (chain p.P s j).op ((p.P (2^j*s)).displacement (p.barrier.u t q)) q -
      2 * (p.barrier.e * (2^j*s/t)) ≤ p.term s t q (j+1) :=
  (p.P (2^j*s)).cutoff_gain _ (chain p.P s j) (p.barrier.range t ht htT q)
    (mul_nonneg p.barrier.error (by positivity))
    (p.barrier.drift t ht htT (2^j*s) (by positivity) (by linarith only [fits, ht]) q) q

end HeatSystem

/-- Analytic inputs to the dyadic comparison. The proof chooses
an endpoint and derives the increment at each admissible step. -/
def HeatData (dist : ℝ → X → X → ℝ) (A R T g C : ℝ) : Prop :=
  Nonempty (HeatSystem dist A R T g C)

/-- From two truncated barriers and two Harnack bounds to the data
needed in §5. The height K can depend on R. The final height A can
be chosen using just the centre and drift bounds at that height. -/
theorem HeatData.of_barriers {L : ℝ} (hd : HeatDistance dist T)
    (a : HeatBarrier dist P A T) (b : HeatBarrier dist P K T)
    (narrow : HeatHarnack dist half P T R L)
    (wide : HeatHarnack dist half P T (K + A) H)
    (hL : 0 ≤ L) (hH : 0 < H)
    (sep : L * (b.d + b.e) < 1/2) (small : a.d + a.e ≤ 1/16)
    (reward : H * g ≤ 1/8) (loss : 4 * a.e ≤ C) :
    HeatData dist A R T g C := by
  refine ⟨⟨hd, P, half, a, K, H, b.pos.le, hH, ?_, wide, small, reward, loss⟩⟩
  intro s hs r hsr hr _ _ close
  exact (b.rough hd (hs.trans_le hsr) hr hs hsr narrow hL sep close).le

/-- Equation (5.6). Index j starts with Q₁, including its initial
average at s. The choice of endpoint is made anew at each step. -/
theorem HeatData.gain (h : HeatData dist A R T g C) : HeatGain dist A R T g C := by
  obtain ⟨p⟩ := h
  intro t ht htT s hs _ x y close far
  refine ⟨fun j => p.term s t x (j+1) + p.term s t y (j+1), ?_, ?_⟩
  · intro j
    have bd (q : X) : 0 ≤ p.term s t q (j+1) ∧ p.term s t q (j+1) ≤ 1 :=
      (Markov.chain p.P s (j+1)).cutoff_range _ (p.barrier.range t ht htT q) q
    exact ⟨add_nonneg (bd x).1 (bd y).1, by linarith only [(bd x).2,(bd y).2]⟩
  intro j fits
  let V (q : X) := (p.P (2^(j+1)*s)).displacement (p.barrier.u t q)
  let Q := Markov.chain p.P s (j+1)
  have pos (q : X) : 0 ≤ Q.op (V q) q :=
    Q.nonneg _ ((p.P _).displacement_nonneg _) q
  have reward : g ≤ Q.op (V x) x + Q.op (V y) y := by
    obtain ⟨q,hq,hit⟩ := p.endpoint_gain ht htT hs close far _ fits
    rcases hq with rfl|rfl
    · exact hit.trans (le_add_of_nonneg_right (pos y))
    · exact hit.trans (le_add_of_nonneg_left (pos x))
  unfold Q V at reward
  have cost := mul_le_mul_of_nonneg_right p.loss (by positivity : 0 ≤ 2^(j+1)*s/t)
  linarith only [p.term_gain ht htT hs x _ fits, p.term_gain ht htT hs y _ fits, reward, cost]

end PCF.LCMA
