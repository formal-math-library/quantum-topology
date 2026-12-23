/-
The contact class over the integers in the direct limit of the Floer groups.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.StatementNotions.SignedFloerLimit

/-!
# The contact class over the integers in the direct limit

A supporting open book of a contact structure on `Y` and a basis of arcs of a page give a Heegaard
diagram of `-Y` with a distinguished generator.  The class of this generator, up to sign, is an
element of the Heegaard Floer homology of `-Y` over the integers up to sign, the direct limit of the
groups of all diagrams.

## Main definitions

* `StatementNotions.ContactDiagram X α s`: the diagrams of `(-Y, w)` with a distinguished generator in
  the `Spin^c` structure `s` that open books and arcs give.
* `StatementNotions.IsSignedContactElement D o c`: the element `c` of `ĤF(-Y, w, s; ℤ)` up to sign is
  the contact class that the contact diagram `D` gives for the orientations `o`.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff

namespace StatementNotions

/-- A *contact diagram* of `(-Y, w)` for the structure of `α` on `Y`, in the `Spin^c` structure `s`:
a Heegaard pair whose diagram comes from a supporting open book and a basis of arcs of a page, with
its distinguished generator, which belongs to `s`.

See more: K. Honda, W. H. Kazez and G. Matić, On the contact class in Heegaard Floer homology, J. Differential Geom. 83 (2009), 289-311
Convention: the data are a Heegaard pair, with which a Floer group is formed: the diagram with its analytic data, weakly admissible for `s`, and a generic path of almost complex structures, any one; the open book and the arcs exist, they are no part of the data. -/
structure ContactDiagram (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (s : X.SpinClass) where
  /-- The diagram with its analytic data. -/
  vertex : FloerVertex (reversedBased X.orientation X.basepoint) ⟨{0}, .inl rfl⟩ s
  /-- The distinguished generator. -/
  generator : vertex.diagram.spinGenerators s
  isContactDiagram : IsContactDiagram X.orientation α vertex.diagram generator.1

/-- The element `c` of `ĤF(-Y, w, s; ℤ)`, up to sign, is the *contact class* that the contact
diagram `D` gives for the coherent system of orientations `o`: the class of its distinguished
generator, which is zero if `o` is not in the canonical class.
This is the description of Honda, Kazez and Matić.  Ozsváth and Szabó describe the class by a
two-handle along the binding of an open book, whose map carries a class of a fibred manifold to it.
For systems in the canonical class this is so for every open book with one binding after
sufficiently many stabilisations near the binding, see
`RefinedNotions.exists_genus_forall_isSignedContactElement_iff`.  Without them two open books of one
contact structure may have no such class in common, see
`Supplements.ContactIndependence.exists_books_forall_not_isOpenBookClass`.

See more: ozsvath-szabo-genus-bounds p.16 ; ghiggini-genus-one-fibred p.4
Convention: the hat class over ℤ up to sign, in the form of Honda, Kazez and Matić; zero for a system of orientations outside the canonical class; that all contact diagrams give one element is a theorem, not built in. -/
def IsSignedContactElement {X : BasedThreeManifold}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : X.SpinClass}
    (D : ContactDiagram X α s) (o : D.vertex.diagram.Orientations)
    (c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s) : Prop :=
  ∃ h, IsGeneratorClass D.generator h ∧ c = SignedFloerLimit.of D.vertex o h

end StatementNotions
