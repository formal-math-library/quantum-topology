import Canon.Lemmas.Tangle.Higher.FramedCobordisms

/-!
# The framed cobordism category and the framed bordisms

The deloopings of `HigherTangle.framedCobordisms n` map to those of the framed bordisms by
forgetting the embeddings.

## Main definitions

* `HigherTangle.framedCobordisms.toBord n k`: the map of the `k`-fold deloopings.
-/

open CategoryTheory

namespace HigherTangle

open HigherBord HigherCat

/-- The map from the `k`-fold delooping of the framed cobordism category to that of the framed
bordisms, which forgets the embeddings in Euclidean space. -/
noncomputable def framedCobordisms.toBord (n k : ℕ) :
    (framedCobordisms n).1 k ⟶ underlyingEm k (PBordFrGamma n n) :=
  framedCobordisms.desc
    (fun k => eqToIso (insertIndex_comp_underlyingEm k (PBordFrGamma n n)).symm)
    (fun k => Tang.toBord k n) (fun k => (Tang.stabilisation_comp_toBord k n).symm) k

end HigherTangle
