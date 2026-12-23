/-
Kuperberg's theorem on the B2 spider.
-/
import Canon.FurtherNotions.B2Clasp
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.B2Functor
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The B2 spider presents the fundamental tensor category of `U_q(sp_4)`

The statement of Kuperberg's theorem over `ℂ(q)`: the equivalence, the uniqueness of the
intertwiner of the vertex, the bases by non-elliptic webs, and the dimensions of the clasped web
spaces.
-/

open CategoryTheory MonoidalCategory

namespace Skein.B2

open QuantumGroup FurtherNotions.B2Clasp

/-- Over `ℂ(q)`, `q` the indeterminate, the B2 spider has an interpretation in representations of
`U_q(sp_4)` that is an equivalence onto the tensor products of the two fundamental modules; the
intertwiners `V₁ ⊗ V₁ ⟶ V₂` form a line; for every word `s` the basis webs with ends `s` form a
basis of the web space of `s`, their invariant tensors a basis of the invariants of `V(s)`, and so
the two spaces have the same dimension; and for every sequence `C` of clasps the clasped web space
`W(C)` has the dimension of the invariants of the tensor product `V(wt C)` of the irreducible
modules whose highest weights are the weights of the clasps.

First proved or stated (we believe): Kuperberg (1996), Spiders for rank 2 Lie algebras; Kuperberg (1994), The quantum G2 link invariant [spanning, single-end basis: Stanley, Stembridge].
See more: kuperberg-spiders p.25
Catalogue: qt-thm-w-kuperberg-s-b2-spider-presents-the-sp-4-fundamen -/
theorem exists_spiderFunctor_equivalence :
    Module.finrank (RatFunc ℂ)
        (B2Fundamental.V₁ (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) ⊗ B2Fundamental.V₁
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) ⟶
          B2Fundamental.V₂ (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) = 1 ∧
      (∃ Φ : SpiderFunctor (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero),
        (Φ.functor.Full ∧ Φ.functor.Faithful ∧
          Φ.functor.essImage = isTensorWord (strandRep
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))) ∧
        ∀ s : List signature.Colour,
          (LinearIndependent (RatFunc ℂ) (basisWeb
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (s := s)) ∧
            Submodule.span (RatFunc ℂ) (Set.range (basisWeb
                (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (s := s))) = ⊤) ∧
          (LinearIndependent (RatFunc ℂ)
              (fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
                Φ.invariant c.1) ∧
            Submodule.span (RatFunc ℂ)
                (Set.range fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
                  Φ.invariant c.1) = ⊤) ∧
          Module.finrank (RatFunc ℂ) ((⟨[]⟩ : Spider
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) ⟶ ⟨s⟩) =
            Module.finrank (RatFunc ℂ)
              (𝟙_ (Hopf.FDRep (RatFunc ℂ)
                  (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                    (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
                tensorWord (strandRep
                    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) s)) ∧
      ∀ C : List (List signature.Colour),
        Module.finrank (RatFunc ℂ) (ClaspedWebSpace
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) =
          Module.finrank (RatFunc ℂ)
            (𝟙_ (Hopf.FDRep (RatFunc ℂ)
                (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                  (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
              tensorWord (simpleRep (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))
                (C.map weight)) := sorry

end Skein.B2
