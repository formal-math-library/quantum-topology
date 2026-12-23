/-
The automorphisms of an enveloping algebra over the simple reflections.
-/
import Canon.Lemmas.Links3.QuantumGroup.ExpAd

/-!
# Lifts of the simple reflections to the enveloping algebra

Let `e_i`, `f_i`, `h_i` be the Chevalley generators of the Lie algebra `𝔤` with a given Cartan
matrix.  The inner derivations `ad e_i` and `ad f_i` of the enveloping algebra `U(𝔤)` are locally
nilpotent, so they have exponentials, which are automorphisms.

## Main definitions

* `Published3.expAdE`, `Published3.expAdF`: the automorphisms `exp (ad e_i)` and `exp (ad f_i)`.
* `Published3.reflectionAutomorphism`: the automorphism `exp (ad e_i) exp (-ad f_i) exp (ad e_i)`.
-/

noncomputable section

namespace Published3

open QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [DecidableEq I] (C : CartanDatum I) (i : I)

/-- The automorphism `exp (ad e_i)` of the enveloping algebra `U(𝔤)`, for a Chevalley generator
`e_i` of the Lie algebra `𝔤` with the Cartan matrix of the datum `C`. -/
def expAdE : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) ≃ₐ[k]
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  expAd k (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
    (ChevalleySerre.exists_ad_serreE_pow_eq_zero k C i)

/-- The automorphism `exp (ad f_i)` of the enveloping algebra `U(𝔤)`, for a Chevalley generator
`f_i` of the Lie algebra `𝔤` with the Cartan matrix of the datum `C`. -/
def expAdF : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) ≃ₐ[k]
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  expAd k (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
    (ChevalleySerre.exists_ad_serreF_pow_eq_zero k C i)

/-- The automorphism `exp (ad e_i) ∘ exp (-ad f_i) ∘ exp (ad e_i)` of the enveloping algebra `U(𝔤)`,
for the Chevalley generators `e_i`, `f_i` of an index `i`.  On the span of the `h_j` it is the
simple reflection `h ↦ h - α_i(h) h_i`.

Original citation: Humphreys, Introduction to Lie Algebras and Representation Theory.
See more: standard notion (Carbone, Feingold and Freyn, A lightcone embedding of the twin building of a
hyperbolic Kac–Moody group, arXiv:1606.05638, Section 2.2)
Convention: `𝔤` is given by Serre's presentation for the matrix `a_ij = α_j(h_i)` of any Cartan datum, and its automorphism is extended to `U(𝔤)`; V. G. Kac (Infinite Dimensional Lie Algebras, Lemma 3.8) uses the inverse `exp (ad f_i) exp (-ad e_i) exp (ad f_i)`. -/
def reflectionAutomorphism : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) ≃ₐ[k]
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  (expAdE k C i).trans ((expAdF k C i).symm.trans (expAdE k C i))

end Published3

end
