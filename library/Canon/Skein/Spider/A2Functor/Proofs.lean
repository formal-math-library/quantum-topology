/-
Proof of Kuperberg's theorem on the A2 spider.
-/
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.A2Invariant
import Canon.Lemmas.Skein.Spider.A2.Equivalence
import Canon.Skein.Spider.A2Functor.Statements
import Mathlib.Analysis.Complex.Basic

/-!
# The A2 spider theorem

The interpretation is the quantum state sum of webs; the non-elliptic webs correspond to the
dominant paths, which bound the invariants.
-/

open CategoryTheory MonoidalCategory

namespace Skein.A2

open QuantumGroup

/-- Over `ℂ(q)` the A2 spider has an interpretation in representations of `U_q(sl_3)` that is an
equivalence onto the tensor products of `V` and `V*`; for every sign word `s` the non-elliptic
webs from the empty word to `s` form a basis of their web space, and their invariant tensors a
basis of the invariants of `V_s`, and so the two spaces have one dimension, as Theorem 6.1 asserts
for clasps of single strands.

Route: the source gets the interpretation from a count of dimensions; here it is the quantum state
sum (`Skein.A2Layers.interpretation`).  As in the source, the relations show that the non-elliptic
webs span (`Skein.A2Layers.span_basisWeb`), and their number is compared with the dimension of the
invariants.  Departures: in place of Theorem 6.2 and Lemma 6.8 on minimal cut paths, a web is grown
from each dominant path that returns to zero and every non-elliptic web is one of these
(`Skein.A2Layers.pathOf_bijective`); independence is read off from the triangular leading states
of the state sums (`Skein.A2Layers.linearIndependent_webState`).  Theorem 5.1, that the webs give
all invariants, which the source takes from Tannaka-Krein duality, is
`Skein.A2Layers.span_map_basisWeb`, from the coordinates of an invariant at these paths and without
a first fundamental theorem. -/
theorem exists_spiderFunctor_equivalence_proved :
    ∃ Φ : SpiderFunctor (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero),
      (Φ.functor.Full ∧ Φ.functor.Faithful ∧
        Φ.functor.essImage =
          isTensorWord (strandRep (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))) ∧
      ∀ s : List signature.Colour,
        (LinearIndependent (RatFunc ℂ)
            (basisWeb (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (s := s)) ∧
          Submodule.span (RatFunc ℂ)
            (Set.range (basisWeb (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (s := s))) = ⊤) ∧
        LinearIndependent (RatFunc ℂ)
            (fun c : {c : signature.WebClass [] s // IsNonElliptic c} =>
              Φ.invariant (basisWeb (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) c)) ∧
          Submodule.span (RatFunc ℂ)
              (Set.range fun c : {c : signature.WebClass [] s // IsNonElliptic c} =>
                Φ.invariant
                  (basisWeb (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) c)) = ⊤ ∧
          Module.finrank (RatFunc ℂ)
              (𝟙_ (Spider (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) ⟶ ⟨s⟩) =
            Module.finrank (RatFunc ℂ)
              (𝟙_ (Hopf.FDRep (RatFunc ℂ)
                  (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                    (RootDatum.rootLattice (glCartan 3)))) ⟶
                tensorWord
                  (strandRep (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) s) := by
  exact ⟨A2Layers.interpretation _,
    ⟨(A2Layers.full_and_faithful_interpretation _).1,
      (A2Layers.full_and_faithful_interpretation _).2, A2Layers.essImage_interpretation _⟩,
    fun s => ⟨⟨A2Layers.linearIndependent_basisWeb _ s, A2Layers.span_basisWeb _ s⟩,
      A2Layers.linearIndependent_invariant _ s, A2Layers.span_invariant _ s,
      (LinearEquiv.ofBijective _ (A2Layers.bijective_mapLin _ s)).finrank_eq.trans
        (A2Layers.invariantEquiv _ s).finrank_eq⟩⟩

end Skein.A2
