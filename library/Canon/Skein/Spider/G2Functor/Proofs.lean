/-
Proof of Kuperberg's theorem on the G2 spider.
-/
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Lemmas.Skein.Spider.G2.Classification
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.G2Functor.Statements
import Mathlib.Analysis.Complex.Basic

/-!
# The G2 spider presents the tensor powers of the seven-dimensional module: proof

The state model interprets the spider, webs reach every invariant, and the non-elliptic webs are
no more than the weight paths to zero, which count the invariants.
-/

open CategoryTheory MonoidalCategory

namespace Skein.G2

open QuantumGroup

/-- Over `ℂ(q)` the G2 spider has an interpretation in representations of `U_q(g_2)`, and every
interpretation is full and faithful with essential image the tensor powers of `V` and takes the
non-elliptic webs with `k` ends to a basis of the invariants of `V^{⊗k}`.

Route: as in the source, the relations show that the non-elliptic webs span
(`Skein.G2.span_nonElliptic_eq_top`), webs reach all invariants
(`Skein.G2.surjective_mapLin`, the source's Theorem 5.1), and injectivity follows from
equinumeration (`Skein.G2.bijective_and_linearIndependent_of_card_le`, its Theorem 6.10 on
unclasped strands).  Departures: the interpretation, which the source finds from the dimensions of
spaces of invariants, is given by explicit tensors whose relations are checked at weight paths
(`Skein.G2.interpretation`); surjectivity is proved at generic `q` by a triangular family of webs
(`Skein.G2.exists_web_coordinates`) and a bound of the invariants by weight paths
(`Skein.G2.invariantPaths_injective`), in place of `q = 1` and Tannaka–Krein duality; clasps (Lemmas
5.2 and 6.11), cut paths (Theorem 6.2, Lemmas 6.4 to 6.8) and the Grothendieck ring are replaced by
the classification of non-elliptic webs as grown webs of weight paths
(`Skein.G2.card_nonElliptic_le`); an arbitrary interpretation agrees with the explicit one up to
gauge (`Skein.G2.exists_gauge`), and on sums because invariants are detected by functionals
(`Skein.G2.map_eq_of_agree`). -/
theorem spiderFunctor_equivalence_proved :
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
                (Set.range fun c :
                    {c : singleSignature.WebClass [] (List.replicate k ()) // IsNonElliptic c} =>
                  Φ.invariant c.1) = ⊤ := by
  exact ⟨⟨interpretation _⟩,
    equivalence_and_basis_of_card_le finite_nonElliptic card_nonElliptic_le⟩

end Skein.G2
