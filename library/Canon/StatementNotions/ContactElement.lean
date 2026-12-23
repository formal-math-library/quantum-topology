/-
The contact class of a contact structure in the direct limit of the Floer groups.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.StatementNotions.FloerLimit

/-!
# The contact class in the direct limit

A supporting open book of a contact structure on `Y` and a basis of arcs of a page give a Heegaard
diagram of `-Y` with a distinguished generator.  The class of this generator is an element of the
Heegaard Floer homology of `-Y`, the direct limit of the groups of all diagrams.

## Main definitions

* `StatementNotions.IsContactElement X α c`: the element `c` of `ĤF(-Y, w)` is the contact class that
  some open book and arcs give.
-/

open FloerAnalysis HeegaardFloer Manifold

open scoped ContDiff DirectSum

noncomputable section

namespace StatementNotions

open scoped Classical in
/-- For groups `A s n` in the parts `s`, mapped by `of` to one group `B s` for each part, and
elements `x` with classes `h` in them, some of them `marked`: the element `c` of the direct sum is
the class of a marked element, in the summand of its part. -/
def IsContactElement.model {S : Type*} {N : S → Type*} {G A : ∀ s, N s → Type*} {B : S → Type*}
    [∀ s, AddCommMonoid (B s)] (marked : ∀ s n, G s n → Prop)
    (isClass : ∀ s n, G s n → A s n → Prop) (of : ∀ s n, A s n → B s) (c : ⨁ s, B s) : Prop :=
  ∃ (s : S) (n : N s) (x : G s n) (h : A s n),
    marked s n x ∧ isClass s n x h ∧ c = DirectSum.of B s (of s n h)

/-- The element `c` of `ĤF(-Y, w)`, the direct sum over the `Spin^c` structures, is a *contact
class* of the structure of `α` on `Y`: some supporting open book and some basis of arcs of a page
have a Heegaard diagram of `(-Y, w)` in which `c` is the class of the distinguished generator, in
the summand of the `Spin^c` structure of this generator.  This is the description of Honda, Kazez
and Matić.  Ozsváth and Szabó describe the class by a two-handle along the binding of an open book,
whose map carries a class of a fibred manifold to it.  This is so for every open book with one
binding after sufficiently many stabilisations near the binding, see
`RefinedNotions.exists_genus_forall_isContactElement_iff`.  Without them two open books of one contact
structure may have no such class in common, see
`Supplements.ContactIndependence.exists_books_forall_not_isOpenBookClass`.

See more: ozsvath-szabo-genus-bounds p.16 ; ozsvath-szabo-genus-bounds p.15
See more: K. Honda, W. H. Kazez and G. Matić, On the contact class in Heegaard Floer homology, J. Differential Geom. 83 (2009), 289-311
Convention: the hat class over F₂, in the form of Honda, Kazez and Matić: the class of a generator, not the image of one under a surgery map; every choice of book, arcs and analytic data gives a class, and that all give one element is a theorem, not built in. -/
def IsContactElement (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s) : Prop :=
  IsContactElement.model (N := FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat)
    (G := fun s n => ↥(n.diagram.spinGenerators s)) (A := fun _ n => n.floerGroup)
    (B := FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat)
    (fun _ n x => IsContactDiagram X.orientation α n.diagram x.1)
    (fun s n x h => IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1) x h)
    (fun _ n h => FloerLimit.of n h) c

end StatementNotions

end
