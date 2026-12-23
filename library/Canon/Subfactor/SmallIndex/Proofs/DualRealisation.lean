import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# Duals of standard invariants are standard invariants

The dual of the standard invariant of a subfactor of finite index is the standard invariant of a
subfactor on the same space, of the same index, and irreducible when the first one is.

## Main results

* `SmallIndexSubfactors.exists_haveDualStandardInvariants`
-/

open Subfactor

universe w

namespace SmallIndexSubfactors

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The dual standard invariant is realised by a subfactor**: for an irreducible subfactor of
finite index some irreducible subfactor of the same index on the same space has the dual standard
invariant. -/
theorem exists_haveDualStandardInvariants (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ P Q : VonNeumannAlgebra H, P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ IsIrreducible P Q ∧
      VonNeumannAlgebra.jonesIndex P Q = VonNeumannAlgebra.jonesIndex N M ∧
      HaveDualStandardInvariants N M P Q := by
  obtain ⟨M₁, -, -, hM₁, -, hidx, -, -, hd⟩ :=
    exists_haveDualStandardInvariants_basicConstruction hN hM hirr.1 h
  exact ⟨M, M₁, hM, hM₁, isIrreducible_of_haveDual hd hirr, hidx, hd⟩

end SmallIndexSubfactors
