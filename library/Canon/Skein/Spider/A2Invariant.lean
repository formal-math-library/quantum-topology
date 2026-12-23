/-
The invariant tensors of A2 webs.
-/
import Canon.Skein.Spider.A2Functor

/-!
# Invariant tensors of A2 webs

An interpretation sends an element of a web space to an invariant tensor.

## Main definitions

* `Skein.A2.SpiderFunctor.invariant`: the invariant tensor of an element of a web space.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.A2

noncomputable section

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The invariant tensor in `V_s` of an element of the web space of `s`, a combination of webs
from the empty word to `s` modulo the relations.

See more: kuperberg-spiders p.19
Convention: invariants are the maps out of the trivial module, carried by the identifications of the signs and the monoidal structure of the interpretation. -/
def SpiderFunctor.invariant (Φ : SpiderFunctor q) {s : List signature.Colour}
    (w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩) :
    𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
      tensorWord (strandRep q) s :=
  Functor.LaxMonoidal.ε Φ.functor ≫
    Φ.functor.map (X := 𝟙_ (Spider q)) w ≫
      (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s).hom

end

end Skein.A2
