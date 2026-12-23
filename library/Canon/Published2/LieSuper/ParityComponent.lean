import Canon.LieSuper.SuperMatrix

/-!
# The even and the odd component of a matrix over a super vector space

An endomorphism of a super vector space is in one way the sum of one that preserves the degrees and
of one that exchanges them.  For matrices over a super vector space with a homogeneous basis the two
components are cut out entry by entry.
-/

namespace Published2.LieSuper

variable {R : Type*} {ι : Type*} [CommRing R]

/-- The **component of degree `i`** of a square matrix over a super vector space whose basis vectors
have the degrees `ε`: the entry at `(a, b)` is kept if `ε a + ε b = i` and replaced with zero
otherwise.  So a matrix `X` is the sum of its even component `X₀` and its odd component `X₁`.

See more: cdm-vassiliev-book p.470 -/
def parityComponent (ε : ι → ZMod 2) (i : ZMod 2) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := Matrix.of fun a b => if ε a + ε b = i then X a b else 0
  map_add' X Y := by
    ext a b
    by_cases h : ε a + ε b = i <;> simp [h]
  map_smul' c X := by
    ext a b
    by_cases h : ε a + ε b = i <;> simp [h]

end Published2.LieSuper
