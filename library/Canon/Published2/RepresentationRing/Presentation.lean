/-
The universal representation ring of a presented group by generators and relations.
-/
import Canon.Lemmas.Links3.CharacterVariety.RepresentationIdeal
import Canon.Skein.CharacterVariety.Trace

/-!
# The representation ring of a presented group

The universal representation ring of a group has one generic `n × n` matrix for every element of the
group.  For a presented group the matrices of the generators are enough.

## Main definitions

* `Published2.RepresentationRing.presentationEquiv R n rels`: the isomorphism of the universal
  representation ring with the quotient by the ideal of the presentation.
-/

noncomputable section

namespace Published2.RepresentationRing

open Published3.CharacterVariety

variable (R : Type*) [CommRing R] (n : ℕ) {α : Type*} (rels : Set (FreeGroup α))

/-- **The representation ring of a presented group.**  The isomorphism of the universal `SL_n`
representation ring of the group with generators `α` and relators `rels` with the ring of
polynomials in the entries of one generic matrix for every generator, modulo the ideal of the
representation scheme.  It carries the universal matrix of a generator to the class of its generic
matrix.

See more: sikora-sln-character-varieties-graphs p.3 -/
def presentationEquiv : Skein.SLRepRing R n (PresentedGroup rels) ≃ₐ[R]
    MvPolynomial (α × Fin n × Fin n) R ⧸ representationIdeal R n rels :=
  AlgEquiv.ofAlgHom (Skein.SLRepRing.lift (classRep rels))
    (evalRep (Skein.universalRep R n (PresentedGroup rels)))
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun x =>
      (congrArg _ (evalRep_mk _ x.1 x.2.1 x.2.2)).trans <|
        (MvPolynomial.aeval_X _ _).trans (classRep_of_apply rels x.1 x.2.1 x.2.2))
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun x =>
      (congrArg _ (MvPolynomial.aeval_X _ _)).trans (evalRep_classRep _ x.1 x.2.1 x.2.2))

end Published2.RepresentationRing

end
