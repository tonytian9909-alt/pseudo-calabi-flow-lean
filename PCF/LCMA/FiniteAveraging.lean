module

public import PCF.LCMA.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale contraction by finite averaging

In Claim 2.5 one can build an average whose upper bound decreases
without extracting maximizing subblocks. At depth j, j+2 adjacent
blocks suffice. We need no continuity in the scale.
-/
@[expose] public section
namespace PCF.LCMA.Averaging

variable {X : Type*} {f u : ℝ → X → ℝ} {q κ l r B D : ℝ} {F U : X → ℝ}

theorem Block.mono (b : Block f u l r F U) {l' r' : ℝ} (lo : l' ≤ l) (hi : r ≤ r') :
    Block f u l' r' F U := by
  induction b with
  | single a c => exact .single (lo.trans a) (c.trans hi)
  | mix _ _ hp hs sum ih ik => exact .mix ih ik hp hs sum

theorem Block.bounds (b : Block f u l r F U) (h : ∀ t, l ≤ t → t ≤ r → ∀ x, |f t x| ≤ B)
    (x : X) : |F x| ≤ B := by
  induction b with
  | single a c => exact h _ a c x
  | @mix F U G V _ _ p s hp hs sum ih ik =>
    calc
      _ ≤ |p * F x| + |s * G x| := abs_add_le _ _
      _ ≤ p * B + s * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hs]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hp) (mul_le_mul_of_nonneg_left ik hs)
      _ = B := by rw [← add_mul, sum, one_mul]

theorem Block.transfer (b : Block f u l r F U) {G : X → ℝ}
    (h : ∀ t, l ≤ t → t ≤ r → ∀ x, G x + u t x ≤ D) (x : X) : G x + U x ≤ D := by
  induction b with
  | single a c => exact h _ a c x
  | @mix F U J V _ _ p s hp hs sum ih ik =>
    linarith only [mul_le_mul_of_nonneg_left ih hp, mul_le_mul_of_nonneg_left ik hs,
      congrArg (· * (G x - D)) sum]

/-- Keep the first column of the last block separate. Appending a
smaller block pairs this column with the new second column. -/
private theorem chain (hq : 0 < q) (hq₁ : q ≤ 1)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (k : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ (f u : ℝ → X → ℝ), Drop f u q κ →
      ∀ D H : ℝ, (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ t, 0 < t → t ≤ r → ∀ x, u t x ≤ H) →
        ∃ F U, Block f u (d*r) r F U ∧ ∀ x, F x + U x ≤ D) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ t, 0 < t → t ≤ r → ∀ x, u t x ≤ H) →
        ∃ F U G V, Block f u (e*r) r F U ∧ Block f u (e*r) r G V ∧
          (∀ x, G x + V x ≤ D) ∧
          ∀ x, (k+1 : ℝ) * (F x + U x) ≤ k * (D-κ) + G x + H := by
  induction k with
  | zero =>
    refine ⟨d,hd,hd₁,?_⟩
    intro f u _ D H base r hr hr₁ cap
    obtain ⟨F,U,b,h⟩ := base r hr hr₁ cap
    refine ⟨F,U,F,U,b,b,h,?_⟩
    intro x
    have hu := b.transfer (G := fun _ => 0) (D := H)
      (fun t a c y => by simpa using cap t ((mul_pos hd hr).trans_le a) c y) x
    simpa using hu
  | succ k ih =>
    obtain ⟨e,he,he₁,prev⟩ := ih
    have hqe := (mul_le_of_le_one_left he.le hq₁).trans he₁
    refine ⟨d * (q * e),by positivity,(mul_le_of_le_one_left (mul_pos hq he).le hd₁).trans hqe,?_⟩
    intro f u drop D H base r hr hr₁ cap
    obtain ⟨F,U,G,V,b,g,upper,est⟩ := prev f u drop D H base r hr hr₁ cap
    let z := q * (e*r)
    have hz : 0 < z := by unfold z; positivity
    have hz₁ : z ≤ r := by
      unfold z
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hr.le hqe
    obtain ⟨J,L,j,top⟩ := base z hz (hz₁.trans hr₁) (fun t a c => cap t a (c.trans hz₁))
    have pair := j.transfer (G := G) (D := D-κ)
      (fun _ a c => drop (mul_pos he hr) hr₁ g upper ((mul_pos hd hz).trans_le a) c)
    have lo : d*z ≤ e*r := (mul_le_of_le_one_left hz.le hd₁).trans
      (mul_le_of_le_one_left (mul_pos he hr).le hq₁)
    let m := (k : ℝ) + 1
    have hm : 0 < m := by unfold m; positivity
    have add : m/(m+1) + 1/(m+1) = 1 := by rw [← add_div, div_self (by positivity)]
    rw [mul_assoc d, mul_assoc q]
    refine ⟨_,_,J,L,.mix (b.mono lo le_rfl) (j.mono le_rfl hz₁)
      (by positivity) (by positivity) add, j.mono le_rfl hz₁,top,?_⟩
    intro x
    rw [Nat.cast_succ]
    change (m+1) * _ ≤ m * (D-κ) + J x + H
    rw [show (m+1) * (m/(m+1)*F x + 1/(m+1)*J x + (m/(m+1)*U x + 1/(m+1)*L x)) =
        m*(F x + U x) + J x + L x by field_simp; ring]
    unfold m
    linarith only [est x, pair x]

/-- Uniform in both families and in the current ceiling H. -/
theorem improvement (hq : 0 < q) (hq₁ : q ≤ 1) (κ B : ℝ) (j : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (f u : ℝ → X → ℝ), Drop f u q κ →
      (∀ t, 0 < t → t ≤ 1 → ∀ x, |f t x| ≤ B) →
      ∀ H r : ℝ, 0 < r → r ≤ 1 → (∀ t, 0 < t → t ≤ r → ∀ x, u t x ≤ H) →
        ∃ F U, Block f u (d*r) r F U ∧ ∀ x, F x + U x ≤ B + H - j * κ / 2 := by
  induction j with
  | zero =>
    refine ⟨1,zero_lt_one,le_rfl,?_⟩
    intro f u _ bound H r hr hr₁ cap
    rw [one_mul]
    refine ⟨_,_,.single (le_refl r) le_rfl,?_⟩
    intro x
    simpa using add_le_add (abs_le.mp (bound r hr hr₁ x)).2 (cap r hr le_rfl x)
  | succ j ih =>
    obtain ⟨d,hd,hd₁,prev⟩ := ih
    obtain ⟨e,he,he₁,blocks⟩ := chain (X := X) (κ := κ) hq hq₁ hd hd₁ (j+1)
    refine ⟨e,he,he₁,?_⟩
    intro f u drop bound H r hr hr₁ cap
    obtain ⟨F,U,G,V,b,g,_,est⟩ := blocks f u drop _ H (prev f u drop bound H) r hr hr₁ cap
    refine ⟨F,U,b,?_⟩
    intro x
    have hG := (abs_le.mp (g.bounds
      (fun t a c => bound t ((mul_pos he hr).trans_le a) (c.trans hr₁)) x)).2
    apply le_of_mul_le_mul_left _ (show 0 < ((↑(j+1 : ℕ) : ℝ) + 1) by positivity)
    refine (est x).trans ?_
    rw [Nat.cast_succ]
    linarith only [hG]

/-- Obtain any prescribed decrease in the second column, at the cost
of shrinking the interval by a fixed factor. -/
theorem contraction (hq : 0 < q) (hq₁ : q < 1) (hκ : 0 < κ) (B L : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (f u : ℝ → X → ℝ), Drop f u q κ →
      (∀ t, 0 < t → t ≤ 1 → ∀ x, |f t x| ≤ B) →
      ∀ H r : ℝ, 0 < r → r ≤ 1 → (∀ t, 0 < t → t ≤ r → ∀ x, u t x ≤ H) →
        ∀ v, 0 < v → v ≤ a*r → ∀ x, u v x ≤ H - L := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((2*B+L)*2 / κ)
  obtain ⟨d,hd,hd₁,improve⟩ := improvement (X := X) hq hq₁.le κ B j
  refine ⟨q*d, mul_pos hq hd, (mul_le_of_le_one_right hq.le hd₁).trans_lt hq₁,?_⟩
  intro f u drop bound H r hr hr₁ cap v hv hv₁ x
  obtain ⟨F,U,b,est⟩ := improve f u drop bound H r hr hr₁ cap
  rw [mul_assoc] at hv₁
  have low := (abs_le.mp (b.bounds
    (fun t a c => bound t ((mul_pos hd hr).trans_le a) (c.trans hr₁)) x)).1
  linarith only [hκ, (div_lt_iff₀ hκ).mp hj, low, drop (mul_pos hd hr) hr₁ b est hv hv₁ x]

end PCF.LCMA.Averaging
