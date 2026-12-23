/-
The first homology of the group of a closed oriented surface, and the matrices by which the
automorphisms of the group act on it.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The first homology of a surface group

Let `SurfaceGroup g` be the group of the closed oriented surface of genus `g`, with the generators
`a i`, `b i` for `i < g` and the relator `⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆`.  Its first homology
with coefficients in a ring `R`, for instance `ℤ` or `ℤ/n`, is free with the classes of the
generators as basis.

## Main definitions

* `Published2.SurfaceGroup.homologyClass R g`: the class of an element in the first homology, as a
  vector of coordinates.
* `Published2.SurfaceGroup.homologyMatrix R φ`: the matrix by which an endomorphism `φ` of the
  group, for instance an automorphism, acts on the first homology.
-/

namespace Published2.SurfaceGroup

variable (R : Type*) [Ring R]

/-- The class of an element of the group of the closed oriented surface of genus `g` in the first
homology `H₁(S; R)` of the surface, in the basis of the classes of the standard generators: the
homomorphism that sends the generator `a i` to the basis vector with index `inl i` and the generator
`b i` to the one with index `inr i`.  For `R = ℤ` this is the abelianisation of the group, and for
`R = ℤ/n` its reduction modulo `n`.

See more: standard textbooks
Convention: the homology group is written by coordinates in the classes of the standard generators. -/
def homologyClass (g : ℕ) : SurfaceGroup g →* Multiplicative (Fin g ⊕ Fin g → R) :=
  PresentedGroup.toGroup (f := fun x => Multiplicative.ofAdd (Pi.single x 1)) <| by
    rintro _ rfl
    rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      mul_comm]

/-- The matrix of the action of an endomorphism `φ` of the group of the closed oriented surface of
genus `g` on the first homology `H₁(S; R)`: its columns are the classes of the images under `φ` of
the standard generators `a i` and `b i`.  On the automorphisms that preserve the orientation, which
stand for the mapping classes of the surface, this is the symplectic representation, with integral
entries or modulo `n`.

See more: standard textbooks
Convention: matrices act on columns, so the matrix of a composite is the product in the same order; indices `inl i` and `inr i` stand for `a i` and `b i`. -/
def homologyMatrix {g : ℕ} (φ : SurfaceGroup g →* SurfaceGroup g) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  Matrix.of fun x y => (homologyClass R g (φ (PresentedGroup.of y))).toAdd x

end Published2.SurfaceGroup
