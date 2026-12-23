import Canon.Tangle.Higher.Evaluation
import Canon.HigherCat.Adjoints
import Canon.HigherCat.NFold

/-!
# The tangle hypothesis for pointed higher categories with adjoints

Pointed functors from the higher category of framed tangles of codimension `k` to a pointed
higher category with adjoints are classified by the `k`-endomorphisms of the chosen object:
evaluation at the origin of `ℝ^k` is a weak homotopy equivalence.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherCat

/-- **The tangle hypothesis** (Ayala–Francis, Corollary 3.16; Lurie, Theorem 4.4.7). Let `n`
and `k` be natural numbers, and let `C` be a complete `(k+n)`-fold Segal space that has
adjoints, with a chosen object `x`. Then evaluation at the origin of `ℝ^k` is a weak homotopy
equivalence from the space of pointed maps from the `(k+n)`-uple simplicial space `Tang 0 k n`
of framed `n`-dimensional tangles of codimension `k`, pointed by the empty tangles, to `C`,
pointed by `x`, onto the space of `k`-endomorphisms of `x`. The completion of the framed tangles
is not formed: the levels of `C` are Kan complexes and `C` is complete, so that the pointed maps
into `C` from the framed tangles are those from a completion of them. Ayala and Francis derive
the statement from their Conjecture 1.2; it is stated here without that assumption, as in
Lurie's theorem, where the functors with a given value `1` on the base point are classified by
the objects of the `k`-fold loop category at `1`.

Catalogue: qt-cor-tangle-hypothesis

First proved or stated (we believe): Baez, Dolan (1995), Higher-dimensional algebra and topological quantum field theory [conjectured]; Lurie (2009), On the classification of topological field theories [unpointed form, proof sketch]; Ayala, Francis (2017), The cobordism hypothesis [this form, conditional on a conjecture].
See more: lurie-classification-tft-cobordism-hypothesis p.107
See more: ayala-francis-cobordism-hypothesis p.23

Convention: an (∞,n+k)-category is a complete (n+k)-fold Segal space; the tangles are not completed, the pointed maps into a complete C being the same; the source's Conjecture 1.2 is not assumed: this is Lurie's Theorem 4.4.7. -/
theorem isWeakEquivalence_evOrigin (n k : ℕ) (C : NUpleSimplicialSpace.{0} (k + n))
    (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) (x : C.Obj) :
    IsWeakEquivalence (evOrigin k n C x) := sorry

end HigherTangle
