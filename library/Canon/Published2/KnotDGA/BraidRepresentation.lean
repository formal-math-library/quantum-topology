import Canon.Braid.Stabilisation
import Canon.Lemmas.KnotContact.HomologyAction
import Canon.Published2.KnotDGA.CordAlgebra

/-!
# The representation of the braid group on the algebra of cords

* `Published2.KnotDGA.crossingAutomorphism R k`: the automorphism of an Artin generator.
* `Published2.KnotDGA.braidRepresentation R n`: the homomorphism `φ` from the braid group on `n`
  strands to the automorphisms of the algebra of cords.
* `Published2.KnotDGA.extendedRepresentation R n`: the homomorphism `φ^ext`, for one more strand that
  the braids leave alone.

The matrices `Φ^L` and `Φ^R` of a braid are `KnotContact.leftMatrix` and `KnotContact.rightMatrix`.
-/

noncomputable section

namespace Published2.KnotDGA

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Words that represent one braid act in one way on the cords. -/
private theorem braidAction_congr {w w' : List (Fin (n - 1) × Bool)}
    (h : homologyBraidAction R n w = homologyBraidAction R n w') :
    (braidAction R n w : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n)) = braidAction R n w' := by
  have e (u : List (Fin (n - 1) × Bool)) : (braidAction R n u).1.1 = homologyBraidAction R n u := by
    induction u with
    | nil => rfl
    | cons g u ih => exact congrArg (homologyLetterAction R n g).comp ih
  change (braidAction R n w).1.2 = (braidAction R n w').1.2
  rw [(braidAction R n w).2 1, (braidAction R n w').2 1, e, e, h]

variable (R) in
/-- The automorphism `φ` of the Artin generator `σ k`, which crosses the strands `k` and `l = k + 1`. It
sends `a k l ↦ -a l k`, `a l k ↦ -a k l` and, for every other strand `i`, `a i l ↦ a i k`,
`a l i ↦ a k i`, `a i k ↦ a i l - a i k a k l` and `a k i ↦ a l i - a l k a k i`. It fixes the other
cords.

See more: eens-knot-contact-homology p.4
See more: ng-knot-braid-invariants p.5
Convention: sources differ in signs: EENS's are taken, at one central value of all meridians, which then drop out; Ng's first automorphism is this one up to signs of the cords and of the strands. -/
def crossingAutomorphism (k : Fin (n - 1)) : CordAlgebra R (Fin n) ≃ₐ[R] CordAlgebra R (Fin n) :=
  .ofAlgHom
    (FreeAlgebra.lift R fun p => crossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2)
    (FreeAlgebra.lift R fun p => inverseCrossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2)
    (braidAction_congr (w := [(k, true), (k, false)]) (w' := [])
      (crossHom_comp_crossInvHom (k := letterFst k) (l := letterSnd k) rfl).1)
    (braidAction_congr (w := [(k, false), (k, true)]) (w' := [])
      (crossHom_comp_crossInvHom (k := letterFst k) (l := letterSnd k) rfl).2)

private theorem apply_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (x : CordAlgebra R (Fin n)) : braidAction R n w x = braidAction R n w' x :=
  DFunLike.congr_fun (braidAction_congr (homologyBraidAction_eq_of_mk_eq h)) x

variable (R n)

/-- The representation `φ` of the braid group on `n` strands by automorphisms of the algebra of cords:
the homomorphism that sends each Artin generator to its automorphism `crossingAutomorphism`.

See more: eens-knot-contact-homology p.4
See more: ng-knot-braid-invariants p.5
Convention: a product of braids acts by the composite, the first factor outermost; the signs are those of `crossingAutomorphism`. -/
def braidRepresentation :
    Braid.BraidGroup n →* (CordAlgebra R (Fin n) ≃ₐ[R] CordAlgebra R (Fin n)) :=
  Braid.BraidGroup.lift (crossingAutomorphism R)
    (fun i j h => AlgEquiv.ext <| apply_eq_of_mk_eq (w := [(i, true), (j, true)])
      (w' := [(j, true), (i, true)]) (Braid.BraidGroup.σ_comm h))
    (fun i j h => AlgEquiv.ext <| apply_eq_of_mk_eq (w := [(i, true), (j, true), (i, true)])
      (w' := [(j, true), (i, true), (j, true)]) (Braid.BraidGroup.σ_braid h))

/-- The extended representation `φ^ext` of the braid group on `n` strands by automorphisms of the
algebra of cords on `n + 1` strands: a braid acts through `φ` as the braid with one more strand, the
last one, that does not interact with the others.

See more: ng-knot-braid-invariants p.6
See more: ng-framed-knot-contact p.7
Convention: the new strand, `*` in the source, is the last one; the signs are those of `crossingAutomorphism`. -/
def extendedRepresentation :
    Braid.BraidGroup n →* (CordAlgebra R (Fin (n + 1)) ≃ₐ[R] CordAlgebra R (Fin (n + 1))) :=
  (braidRepresentation R (n + 1)).comp (Braid.BraidGroup.inclSucc n)

end Published2.KnotDGA
