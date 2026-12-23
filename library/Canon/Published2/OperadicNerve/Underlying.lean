import Canon.Lemmas.Links2.OperadicNerve.Coloured

/-!
# The simplicial set underlying an operadic nerve

The finite sequences of colours of a simplicial coloured operad `O` are the objects of the
simplicial category of operators.  Its homotopy coherent nerve is the operadic nerve of `O`, which
lies over the nerve of pointed finite sets.  The part over the pointed set `⟨1⟩` is the homotopy
coherent nerve of the simplicial category underlying `O`, which is made of the colours and the
operations with one input.

## Main definition

* `Published2.OperadicNerve.underlyingIso`: the isomorphism of the homotopy coherent nerve of the
  underlying simplicial category with the fibre over `⟨1⟩`.
-/

universe u v

open CategoryTheory InfinityCat FurtherNotions.SimplicialOperad

namespace Published2.OperadicNerve

/-- The canonical isomorphism of simplicial sets between the homotopy coherent nerve of the
simplicial category underlying a simplicial coloured operad `O` and the fibre of the operadic nerve
of `O` over the pointed set `⟨1⟩`.  A colour goes to the sequence with this one member, and an
operation with one input to the map of such sequences that it gives.

See more: lurie-ha p.177 -/
noncomputable def underlyingIso (O : SimplicialColoredOperad.{u, v}) :
    SimplicialNerve (Underlying O) ≅ (underlying (operadicNerveProj O) : SSet.{max u v}) :=
  haveI := isIso_lift_ofUnderlyingNerve O
  asIso (SSet.Subcomplex.lift (ofUnderlyingNerve O)
    (range_le_fibre _ _ _ ofUnderlyingNerve_comp_proj))

end Published2.OperadicNerve
