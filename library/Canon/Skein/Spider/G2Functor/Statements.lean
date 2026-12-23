/-
Kuperberg's theorem on the G2 spider.
-/
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.G2Functor
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The G2 spider presents the tensor powers of the seven-dimensional module

The statement of Kuperberg's theorem over `ℂ(q)`, for every admissible interpretation.
-/

open CategoryTheory MonoidalCategory

namespace Skein.G2

open QuantumGroup

/-- Over `ℂ(q)`, `q` the indeterminate, the G2 spider has an interpretation in representations of
`U_q(g_2)`, and every interpretation is full and faithful with essential image the tensor powers
of `V` and takes the non-elliptic webs with `k` ends to a basis of the invariants of `V^{⊗k}`.

First proved or stated (we believe): Kuperberg (1996), Spiders for rank 2 Lie algebras; Kuperberg (1994), The quantum G2 link invariant [webs span the invariants]; Schwarz (1988), Invariant theory of G2 and Spin7 [used for spanning].
See more: kuperberg-spiders p.25
Catalogue: qt-thm-w-kuperberg-s-g2-spider-theorem -/
theorem spiderFunctor_equivalence :
    Nonempty (SpiderFunctor (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) singleSignature) ∧
      ∀ Φ : SpiderFunctor (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) singleSignature,
        (Φ.functor.Full ∧ Φ.functor.Faithful ∧
          Φ.functor.essImage = isTensorWord (fun _ : singleSignature.Colour => G2Fundamental.V
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))) ∧
        ∀ k : ℕ,
          LinearIndependent (RatFunc ℂ)
              (fun c : {c : singleSignature.WebClass [] (List.replicate k ()) // IsNonElliptic c} =>
                Φ.invariant c.1) ∧
            Submodule.span (RatFunc ℂ)
                (Set.range fun c : {c : singleSignature.WebClass [] (List.replicate k ()) //
                    IsNonElliptic c} =>
                  Φ.invariant c.1) = ⊤ := sorry

end Skein.G2
