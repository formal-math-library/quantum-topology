/-
Equivalence classes of irreducible matrix representations.
-/
import Canon.Lemmas.MatrixRep.Basic

/-!
# The set of irreducible representations

`MatrixRep.Irrep k R` is the set of equivalence classes of finite-dimensional irreducible matrix
representations of the `k`-algebra `R`.  Each class has a dimension.  The central character of a
class is defined in `Canon.RepresentationTheory.CentralCharacter`.
-/

namespace MatrixRep

variable (k : Type*) (R : Type*) [Field k] [Ring R] [Algebra k R]

/-- Equivalence, as an equivalence relation on the irreducible matrix representations of
dimension `n`. -/
def irreducibleSetoid (n : ℕ) :
    Setoid {ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k // IsIrreducible ρ} where
  r ρ₁ ρ₂ := IsEquivalent ρ₁.1 ρ₂.1
  iseqv := ⟨fun ρ => IsEquivalent.refl ρ.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The set of equivalence classes of finite-dimensional irreducible matrix representations of the
`k`-algebra `R`: a dimension `n` together with a class of irreducible representations
`R →ₐ[k] Matrix (Fin n) (Fin n) k` modulo conjugation by invertible matrices.

See more: fkl-unicity p.5 -/
def Irrep : Type _ :=
  Σ n : ℕ, Quotient (irreducibleSetoid k R n)

namespace Irrep

variable {k R}

/-- The equivalence class of an irreducible matrix representation. -/
def mk {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) : Irrep k R :=
  ⟨n, Quotient.mk (irreducibleSetoid k R n) ⟨ρ, h⟩⟩

/-- The dimension of a class of irreducible representations: the size `n` of its matrices.

See more: fkl-unicity p.5 -/
def dim (x : Irrep k R) : ℕ :=
  x.1

end Irrep

end MatrixRep
