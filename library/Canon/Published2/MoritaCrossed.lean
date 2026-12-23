import Canon.Published2.HeisenbergGroup
import Canon.Published2.HumphriesHomology
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Morita's crossed homomorphism

The fundamental group of the oriented surface of genus `g` with one boundary circle is free on the
standard generators `a₁, b₁, …, a_g, b_g`, and the mapping classes act on it.  The intersection
numbers of the letters of a word give a function `d` on this group.  It is not a homomorphism, but
the difference of `d` and its translate by a mapping class is one, so that it is the intersection
number with a homology class; this class is the value of the crossed homomorphism.

## Main definitions

* `Published2.MoritaCrossed.letterPairing x`: the number `d(x)`.
* `Published2.MoritaCrossed.crossedHom φ`: the value of the crossed homomorphism at `φ`.
-/

open Published2.HumphriesHomology

noncomputable section

namespace Published2.MoritaCrossed

variable {g : ℕ}

/-- The sum `d(x) = ∑_{i < j} xᵢ · xⱼ` of the **intersection numbers of the letters** of an element
`x = x₁ ⋯ xₙ` of the free group on the standard generators, where each letter `xᵢ` is a generator
or the inverse of one.  It is the second component of the image of `x` in the Heisenberg group of
the intersection form, for the homomorphism that sends each generator `c` to `([c], 0)`.

See more: standard notion (Morita, Families of Jacobian manifolds and characteristic classes of surface bundles I) -/
def letterPairing (x : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  let F : FreeGroup (Fin g ⊕ Fin g) →* HeisenbergGroup (intersectionForm g) :=
    FreeGroup.lift fun i => (Pi.single i 1, 0)
  (F x).2

/-- The value at `φ` of **Morita's crossed homomorphism** from the mapping class group of the
surface with one boundary circle to its first homology group: the class `k(φ)` with the intersection
numbers `k(φ) · c = d(c) - d(φ⁻¹ c)` with the standard generators `c`.

See more: standard notion (Morita, Families of Jacobian manifolds and characteristic classes of surface bundles I)
Convention: a mapping class is given by its action on the free group; automorphisms that do not come from the surface have values by the same formula. -/
def crossedHom (φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) : Fin g ⊕ Fin g → ℤ :=
  let k (i : Fin g ⊕ Fin g) : ℤ :=
    letterPairing (FreeGroup.of i) - letterPairing (φ⁻¹ (FreeGroup.of i))
  Sum.elim (fun i => k (.inr i)) fun i => -k (.inl i)

end Published2.MoritaCrossed
