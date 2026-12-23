import Canon.Ptolemy.BoundaryUnipotent

/-!
# The flag of a coset of the unipotent group

A coset `g N` of the group `N` of upper unitriangular matrices in `SL(n, ℂ)` is an affine flag. Its
underlying complete flag in `ℂ ^ n` consists of the spans of the first columns of `g`.
-/

open Matrix

namespace Published2.Ptolemy

/-- The member of dimension `j` of the *flag* in `ℂ ^ n` that underlies the coset `x` of the group
`N` of upper unitriangular matrices in `SL(n, ℂ)`: the subspace spanned by the first `j` columns of
the matrices in the coset. The first `j` columns of one of these matrices are enough.

See more: fock-goncharov-moduli-local-systems p.45 -/
def cosetFlag {n : ℕ} (x : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) (j : ℕ) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {v | ∃ (g : SpecialLinearGroup (Fin n) ℂ) (i : Fin n), QuotientGroup.mk g = x ∧
    i < j ∧ (g : Matrix (Fin n) (Fin n) ℂ).col i = v}

end Published2.Ptolemy
