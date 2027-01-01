module

public import PCF.Dissipation.Energy
public import Kahler.External
public import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith

/-!
# Changing the fixed pullback in Proposition 6.7

Tian–Zheng, arXiv:2612.44063v1, (6.28)–(6.30) for real p > 1. The background
potential is zero. For the transformed background, F is the log-Jacobian
ℓ and the normalized potential is u. The map `pre g` acts by g⁻¹ on X.
-/

@[expose] public section
noncomputable section
namespace PCF.Flow

variable {H X : Type*} [PseudoMetricSpace H] [TopologicalSpace X]
variable {G : Type*} [Group G] [MulAction G H] {m : Model H X} {base : H} {b : ℝ}

/-- The function in (6.29). Its trace lower bound is taken in the fixed metric. -/
def Model.jacobianPotential (m : Model H X) (y : H) (x : X) :=
  m.F y x + m.A * m.potential y x

/-- A bounded potential in the original coordinates and a representative in K.
The group element need not vary continuously with the state. -/
def Model.orbitSlice (m : Model H X) (G : Type*) [Group G] [MulAction G H]
    (K : Set H) (B : ℝ) : Set H :=
  {h | (∃ g : G, g • h ∈ K) ∧ ∀ x, |m.potential h x| ≤ B}

/-- The static transfer of log-density bounds uses no topology on the
state space. In particular it applies to compact sets in the strong chart
even when the group action is controlled in a weaker metric. -/
def Model.OrbitDensity (m : Model H X) (G : Type*) [Group G] [MulAction G H] : Prop :=
  ∀ (K : Set H) (C : ℝ), 0 ≤ C →
    (∀ h ∈ K, ∀ x, |m.potential h x| ≤ C ∧ |m.F h x| ≤ C) →
    ∀ B, m.FBound (m.orbitSlice G K B)

/-- Action on potentials, log densities and background integrals. -/
structure ChangeGeometry (G : Type*) [Group G] [MulAction G H] (m : Model H X) (base : H) where
  pre : G → X → X
  contPre : ∀ g, Continuous (pre g)
  zero : ∀ x, m.potential base x = 0
  potential : ∀ g : G, ∀ h x,
    m.potential (g • h) x = m.potential (g • base) x + m.potential h (pre g x)
  density : ∀ g : G, ∀ h x, m.F (g • h) x = m.F (g • base) x + m.F h (pre g x)
  substitution : ∀ g : G, ∀ f : X → ℝ, Continuous f →
    m.mean (fun x => Real.exp (m.F (g • base) x) * f (pre g x)) = m.mean f

/-- Only the consequences needed for (6.28)–(6.30). -/
structure ChangeInputs (G : Type*) [Group G] [MulAction G H] (m : Model H X) (base : H)
    extends ChangeGeometry G m base where
  boundJ : ∀ D : ℝ, ∃ R : ℝ, ∀ y, dist base y ≤ D → m.mean (m.potential y) ≤ R
  boundDist : ∀ R : ℝ, ∃ D : ℝ, ∀ y, m.mean (m.potential y) ≤ R → dist base y ≤ D
  jacobianUpper : ∃ L : ℝ, ∀ g : G, ∀ x,
    m.jacobianPotential (g • base) x ≤ m.mean (m.jacobianPotential (g • base)) + L

namespace ChangeInputs

/-- The bound is uniform in the group element, independently of how
it is obtained. -/
def of_bound (geometry : ChangeGeometry G m base)
    (darvas : Kahler.External.Darvas (fun h => m.mean (m.potential h)) (dist base))
    (bound : ∃ L : ℝ, ∀ g : G, ∀ x,
      m.jacobianPotential (g • base) x ≤ m.mean (m.jacobianPotential (g • base)) + L) :
    ChangeInputs G m base :=
  ⟨geometry, darvas.boundJ, darvas.boundDist, bound⟩

/-- Alternative route via the traced lower bound in (6.29) and a
Green estimate. The chart proof instead uses the alpha invariant. -/
def of_references (geometry : ChangeGeometry G m base)
    (darvas : Kahler.External.Darvas (fun h => m.mean (m.potential h)) (dist base))
    (traceLower : ∀ g : G, ∃ f, m.solves base (m.jacobianPotential (g • base)) f ∧
      ∀ x, -(2 * m.A * m.n) ≤ f x)
    (green : Kahler.External.GreenUpper m.mean (m.solves base)) : ChangeInputs G m base := by
  refine of_bound geometry darvas ?_
  obtain ⟨L, hL⟩ := green (2 * m.A * m.n)
    (mul_nonneg (mul_nonneg (by norm_num) m.positive.le) (Nat.cast_nonneg _))
  refine ⟨L, fun g => ?_⟩
  obtain ⟨f,hf,low⟩ := traceLower g
  exact hL _ f hf low

variable (c : ChangeInputs G m base)
include c

/-- A bounded K-energy and a bounded distance control J plus entropy by (6.12). -/
theorem control (e : EnergyInputs m b) :
    ∀ D A : ℝ, ∃ B : ℝ, ∀ h, dist base h ≤ D → m.mabuchi h ≤ A → m.S h ≤ B := by
  intro D A
  obtain ⟨R, hR⟩ := c.boundJ D
  refine ⟨R + A + b * (1 + R), ?_⟩
  intro h hd he
  unfold Model.S
  have hj := hR h hd
  linarith only [hj, he, (abs_le.mp (e.chen h)).1, mul_le_mul_of_nonneg_left hj e.bpos.le]

variable {p : ℝ}

section
variable (a : MomentData m b p)
include a

omit c [PseudoMetricSpace H] in
/-- Jensen for the normalized log density. -/
theorem mean_log_density_nonpos (y : H) : m.mean (m.F y) ≤ 0 := by
  have h := a.meanComparison (m.F y) (fun _ => 1) (fun x => Real.exp (m.F y x)) 1 1 1
    (a.contF y) continuous_const (a.contF y).rexp (fun x => by
      simpa only [one_mul] using Real.add_one_le_exp (m.F y x))
  rw [a.sameMass y] at h
  linarith only [h]

omit c [PseudoMetricSpace H] in
theorem mean_jacobianPotential_le (y : H) :
    m.mean (m.jacobianPotential y) ≤ m.A * m.mean (m.potential y) := by
  have h := a.meanComparison (m.jacobianPotential y) (m.potential y) (m.F y) 1 (-m.A) 1
    ((a.contF y).add (continuous_const.mul (a.contPotential y))) (a.contPotential y)
    (a.contF y) (by intro x; unfold Model.jacobianPotential; linarith)
  linarith only [h, mean_log_density_nonpos a y]

/-- The uniform upper bound controls the log-Jacobian of both the change of
coordinates and its inverse. Applying the inverse cocycle to the background
then supplies the missing lower bound. We only use boundedness of the
background log density, without any normalization of that function. -/
theorem orbitDensity [CompactSpace X] : m.OrbitDensity G := by
  intro K C hC hk B
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (a.contF base).continuousOn
  obtain ⟨L,bound⟩ := c.jacobianUpper
  let M := C + B
  let J := m.A * (M * m.mean (fun _ => 1)) + L + m.A * M
  have upper (g : G) (cap : ∀ x, |m.potential (g • base) x| ≤ M) (x : X) :
      m.F (g • base) x ≤ J := by
    have cmp := a.meanComparison (m.potential (g • base)) (fun _ => 1) (fun _ => 1)
      1 0 M (a.contPotential _) continuous_const continuous_const (fun y => by
        simpa using (abs_le.mp (cap y)).2)
    have mean : m.mean (m.potential (g • base)) ≤ M * m.mean (fun _ => 1) := by
      simpa using cmp
    have j := (bound g x).trans (add_le_add_left
      ((mean_jacobianPotential_le a _).trans (mul_le_mul_of_nonneg_left mean m.positive.le)) L)
    unfold Model.jacobianPotential at j
    unfold J
    linarith only [j, mul_le_mul_of_nonneg_left (abs_le.mp (cap x)).1 m.positive.le]
  refine ⟨C + |D| + |J|, by positivity, ?_⟩
  rintro h ⟨⟨g,hg⟩,hh⟩ x
  have forward : ∀ y, |m.potential (g • base) y| ≤ M := by
    intro y
    rw [eq_sub_of_add_eq (c.potential g h y).symm]
    exact (abs_sub _ _).trans (add_le_add (hk _ hg y).1 (hh _))
  have inverse : ∀ y, |m.potential (g⁻¹ • base) y| ≤ M := by
    intro y
    have e := c.potential g⁻¹ (g • h) y
    rw [inv_smul_smul] at e
    rw [eq_sub_of_add_eq e.symm, abs_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hk _ hg _).1 (hh y))
  have orig := c.density g⁻¹ (g • h) x
  have ident := c.density g⁻¹ (g • base) x
  rw [inv_smul_smul] at orig ident
  have background : |m.F base x| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD x (Set.mem_univ _)
  have bound := abs_le.mp (hk _ hg (c.pre g⁻¹ x)).2
  apply abs_le.mpr
  constructor
  · linarith only [orig, ident, (abs_le.mp background).1, le_abs_self D,
      upper g forward (c.pre g⁻¹ x), le_abs_self J, bound.1]
  · linarith only [orig, upper g⁻¹ inverse x, le_abs_self J, bound.2, abs_nonneg D]

end

variable (a : MomentInputs m b p)
include a

theorem distance : ∀ B : ℝ, ∃ D : ℝ, ∀ h, m.S h ≤ B → dist base h ≤ D := by
  intro B
  obtain ⟨D, hD⟩ := c.boundDist B
  exact ⟨D, fun h hs => hD h ((le_add_of_nonneg_right (a.entropy_nonneg h)).trans hs)⟩

/-- The inverse displacement controls the lower bound on u_g. -/
theorem potential_lower (g : G) (x : X) :
    -(m.mean (m.potential (g⁻¹ • base)) + b) ≤ m.potential (g • base) x := by
  have hinv := c.potential g (g⁻¹ • base) x
  rw [smul_inv_smul, c.zero] at hinv
  linarith only [hinv, a.supPotential (g⁻¹ • base) (c.pre g x)]

/-- Substitution absorbs one copy of the Jacobian. Only its remaining
p−1 copies enter the pointwise bound. -/
theorem weighted_comparison (g : G) (K : ℝ)
    (hk : ∀ x, (p - 1) * m.F (g • base) x - p * m.A * m.potential (g • base) x ≤ K)
    (h : H) : m.weightedAt p (g • h) ≤ Real.exp K * m.weightedAt p h := by
  have hw := a.weight_continuous
  have hcmp := a.meanComparison (m.weightDensity p (g • h)) (fun _ => 1)
    (fun x => Real.exp (m.F (g • base) x) * m.weightDensity p h (c.pre g x)) 1 0 (Real.exp K)
    (hw _) continuous_const
    ((a.contF _).rexp.mul ((hw h).comp (c.contPre g))) (by
      intro x
      simp only [one_mul, zero_mul, add_zero, Model.weightDensity, momentExponent, ← Real.exp_add,
        Real.exp_le_exp]
      rw [c.density g h, c.potential g h]
      linarith only [hk x])
  rw [c.substitution g _ (hw h), one_mul, zero_mul, add_zero] at hcmp
  exact hcmp

/-- The additive cost is fixed after choosing the order and the displacement
bound, before choosing the group element and the old potential. The two
coefficients reduce to 1 and 3 at p = 2. -/
theorem change : ∀ D : ℝ, ∃ K : ℝ, ∀ g : G, dist base (g • base) ≤ D →
    dist base (g⁻¹ • base) ≤ D → ∀ h, m.logIAt p (g • h) ≤ K + m.logIAt p h := by
  intro D
  obtain ⟨R, hR⟩ := c.boundJ D
  obtain ⟨L, hL⟩ := c.jacobianUpper
  let K := (p - 1) * (m.A * R + L) + (2 * p - 1) * m.A * (R + b)
  refine ⟨K, ?_⟩
  intro g hg hi h
  have hk (x : X) :
      (p - 1) * m.F (g • base) x - p * m.A * m.potential (g • base) x ≤ K := by
    have hu := (hL g x).trans (add_le_add_left
      ((mean_jacobianPotential_le a.toMomentData _).trans
        (mul_le_mul_of_nonneg_left (hR _ hg) m.positive.le)) L)
    have hlo : -(R + b) ≤ m.potential (g • base) x :=
      (neg_le_neg (add_le_add_left (hR _ hi) b)).trans (c.potential_lower a g x)
    unfold Model.jacobianPotential at hu
    unfold K
    have pos : 0 ≤ (2 * p - 1) * m.A :=
      mul_nonneg (by linarith only [a.order]) m.positive.le
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr a.order.le),
      mul_le_mul_of_nonneg_left hlo pos]
  have hlog := Real.log_le_log (a.weightPos _) (c.weighted_comparison a g K hk h)
  rw [Real.log_mul (Real.exp_pos K).ne' (a.weightPos h).ne', Real.log_exp] at hlog
  exact hlog

end ChangeInputs
end PCF.Flow
