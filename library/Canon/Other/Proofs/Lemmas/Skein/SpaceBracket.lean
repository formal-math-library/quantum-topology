import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Crossing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.TrivialCircle
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The bracket on the skein module of space

Over any commutative ring and any unit the Kauffman bracket of diagrams descends to a linear form
on the skein module of space, which is `1` on the empty link. It is compatible with ring maps.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {R : Type*} [CommRing R]

/-- The value of a link in terms of any code of it. -/
lemma linkValue_of_representsFramed (A : Rˣ) {L : FramedLink (𝓡 3) E3} {D : UnorientedDiagram}
    (h : D.RepresentsFramed (toSpatial L)) : linkValue A L = evalAt A D.kauffmanBracket := by
  rw [linkValue_eq A h, diagramValue_eq A h.isPlanar]

variable (A : Rˣ)

/-- The bracket of links in space as a linear form on their skein module. -/
def spaceBracket : SkeinModule (standardOrientation 3) R A →ₗ[R] R :=
  SkeinModule.lift (linkValue A) (fun _ _ => linkValue_eq_of_isotopyStep A)
    (fun _ _ _ h => linkValue_of_kauffmanTriple A h)
    fun _ _ h => linkValue_of_trivialCircle A h

@[simp] lemma spaceBracket_mk (L : FramedLink (𝓡 3) E3) :
    spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) = linkValue A L :=
  SkeinModule.lift_mk _ _ _ _ L

/-- The bracket of the class of a link with a given code. -/
theorem spaceBracket_mk_of_representsFramed {L : FramedLink (𝓡 3) E3} {D : LinkDiagram}
    (h : D.RepresentsFramed (toSpatial L)) :
    spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
      evalAt A D.toUnorientedDiagram.kauffmanBracket :=
  (spaceBracket_mk A L).trans
    (linkValue_of_representsFramed A (.of_linkDiagram h (UnorientedDiagram.isIso_refl _)))

/-- The bracket of the empty link is `1`. -/
@[simp] theorem spaceBracket_empty :
    spaceBracket A
      (SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3)) = 1 :=
  (spaceBracket_mk A _).trans (linkValue_of_numComponents_eq_zero A rfl)

/-- The empty link is not zero in the skein module of space over a nontrivial ring. -/
theorem mk_empty_ne_zero [Nontrivial R] :
    SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink (𝓡 3) E3) ≠ 0 := fun h => by
  simpa [h] using spaceBracket_empty A

/-- Evaluation of Laurent polynomials commutes with ring maps. -/
lemma map_evalAt {S : Type*} [CommRing S] (f : R →+* S) (P : LaurentPolynomial ℤ) :
    f (evalAt A P) = evalAt (Units.map (f : R →* S) A) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, evalAt_T, evalAt_T, evalAt, LaurentPolynomial.eval₂_C, evalAt,
      LaurentPolynomial.eval₂_C, ← map_zpow, Units.coe_map]
    simp

/-- The bracket of a link commutes with ring maps. -/
theorem linkValue_map {S : Type*} [CommRing S] (f : R →+* S) (L : FramedLink (𝓡 3) E3) :
    linkValue (Units.map (f : R →* S) A) L = f (linkValue A L) := by
  have h := someDiagram_representsFramed L
  rw [linkValue_of_representsFramed _ h, linkValue_of_representsFramed _ h, map_evalAt]

end Canon.Skein.SpaceBracket
