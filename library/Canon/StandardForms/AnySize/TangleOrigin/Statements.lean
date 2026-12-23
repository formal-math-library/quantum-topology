import Canon.HigherCat.Adjoints
import Canon.HigherCat.NFold
import Canon.StandardForms.AnySize.TangleOrigin

/-!
# The tangle hypothesis for pointed higher categories with adjoints, for targets of any size

A pointed `(∞, k+n)`-category with adjoints is presented by a complete `(k+n)`-fold Segal space
whose levels lie in an arbitrary universe, to which the framed tangles are lifted.
-/

universe w

open HigherCat

namespace StandardForms.AnySize

/-- **The tangle hypothesis for targets of any size** (Lurie, Theorem 4.4.7; Ayala–Francis,
Corollary 3.16). Let `n` and `k` be natural numbers, and let `C` be a complete `(k+n)`-fold Segal
space, of whatever universe, that has adjoints, with a chosen object `x`. Then evaluation at the
origin of `ℝ^k` is a weak homotopy equivalence from the space of pointed maps from the framed
`n`-dimensional tangles of codimension `k`, lifted to the universe of `C` and pointed by the empty
tangles, to `C`, pointed by `x`, onto the space of `k`-endomorphisms of `x`.

The completion of the tangles is not formed: `C` is complete with Kan complexes as levels, so that
the pointed maps into it from the tangles are those from a completion of them. Ayala and Francis
assume their Conjecture 1.2; here it is not assumed, as in Lurie's theorem, where the functors with
the value `x` on the base point are classified by the objects of the `k`-fold loop category at `x`.

Catalogue: qt-thm-w-std-anysize-isweakequivalence-evorigin

See more: lurie-classification-tft-cobordism-hypothesis p.107
See more: ayala-francis-cobordism-hypothesis p.23
Convention: an (∞,n+k)-category is a complete (n+k)-fold Segal space; small tangles lifted to the universe of C, not completed, the pointed maps into a complete C being the same; the source's Conjecture 1.2 is not assumed: this is Lurie's Theorem 4.4.7. -/
theorem isWeakEquivalence_evOrigin (n k : ℕ) (C : NUpleSimplicialSpace.{w} (k + n))
    (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) (x : C.Obj) :
    IsWeakEquivalence (liftedEvOrigin k n C x) :=
  sorry

end StandardForms.AnySize
