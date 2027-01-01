module

public import Kahler.ConnectedMaximal
public import Kahler.MaximalTruncation

/-! # The domain version of the Monge–Ampère maximality criterion -/

@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory

/-- Błocki, Vienna notes, Theorem 3.11, specialized to bounded potentials.
The domain is connected and the competing PSH functions may take the
value minus infinity. Only the reference potential needs a uniform bound. -/
def DomainMaximality (m : ℕ) : Prop :=
  ∀ Ω : Set (Fin m → ℂ), IsOpen Ω → IsConnected Ω → ∀ v, boundedPSH Ω v →
    ∀ μ, IsLocalMA v μ → (ExtendedMaximal Ω v ↔ μ univ = 0)

variable {m : ℕ}

/-- Remove singular competitors before passing to arbitrary open sets. -/
theorem DomainMaximality.toConnected (ref : DomainMaximality m) :
    ConnectedMaximality m := by
  intro Ω op conn v p μ ma
  exact p.compactMaximal_iff_extended.trans (ref Ω op conn v p μ ma)

/-- Criterion consumed by the local comparison in the obstacle proof. -/
theorem DomainMaximality.toLocal (ref : DomainMaximality m) : LocalMaximality m :=
  ref.toConnected.toLocal

/-- An existing criterion for bounded competitors suffices for the
domain statement, by lower truncation at a bound for the potential. -/
theorem LocalMaximality.toDomain (ref : LocalMaximality m) : DomainMaximality m := by
  intro Ω op _ v p μ ma
  exact p.compactMaximal_iff_extended.symm.trans (ref Ω op v p μ ma)

theorem domainMaximality_iff_local : DomainMaximality m ↔ LocalMaximality m :=
  ⟨DomainMaximality.toLocal, LocalMaximality.toDomain⟩

end Kahler.InverseCapacity
