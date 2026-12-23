/-
Kuperberg's theorem on the A2 spider.
-/
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.A2Invariant
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The A2 spider presents the invariant theory of `U_q(sl_3)`

The statement of Kuperberg's theorem: over `ℂ(q)` the A2 spider is the category of tensor products
of `V` and `V*`, and the non-elliptic webs form bases of its web spaces.  The parameter is the
variable of `ℂ(q)`, which `Canon.QuantumGroup.GenericParameterFact` shows is no root of unity.
-/

open CategoryTheory MonoidalCategory

namespace Skein.A2

open QuantumGroup

/-- Over `ℂ(q)`, `q` the indeterminate, the A2 spider has an interpretation in representations of
`U_q(sl_3)` that is an equivalence onto the tensor products of `V` and `V*`; for every sign word `s` the non-elliptic
webs from the empty word to `s` form a basis of their web space, and their invariant tensors a
basis of the invariants of `V_s`, and so the two spaces have one dimension, as Theorem 6.1 asserts
for clasps of single strands.

First proved or stated (we believe): Kuperberg (1996), Spiders for rank 2 Lie algebras; Kuperberg (1994), The quantum G2 link invariant [spanning and consistency, latter independently Jaeger].
See more: kuperberg-spiders p.20
Catalogue: qt-thm-w-kuperberg-s-a2-spider-theorem -/
theorem exists_spiderFunctor_equivalence :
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
                  (strandRep (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) s) := sorry

end Skein.A2
