/-
Virtual links as stable equivalence classes of links in thickened surfaces: statements.
-/
import Canon.Virtual.GaussDiagramOf
import Canon.Manifold.DiffeomorphicPairs
import Canon.Virtual.StableEquivalence
import Canon.Virtual.VirtualLink

/-!
# Virtual links and links in thickened surfaces

Two statements on links in thickened closed oriented surfaces up to stable equivalence: their
classes correspond to the virtual links through the Gauss diagram of a regular projection, and
every class contains an irreducible pair, which is unique up to isomorphism and also up to
diffeomorphism of pairs.
-/

namespace Virtual

/-- Every link in a thickened closed oriented surface is isotopic to one whose projection to the
surface is regular, so that it has a Gauss diagram.  There is a map `Φ` from the stable
equivalence classes of oriented links in thickened surfaces to the oriented virtual links, with
any number of components, which sends the class of a pair `P` to the virtual link of which `G` is
a diagram, whenever `G` is a Gauss diagram of `P`; this map is a bijection.  So the virtual link
of a link in a thickened surface is the same for stably equivalent pairs, distinct classes give
distinct virtual links, and every virtual link arises.

Catalogue: qt-thm-virtual-links-are-stable-classes-of-links-in-thickened-surfaces
First proved or stated (we believe): Carter, Kamada, Saito (2000), Stable equivalence of knots on surfaces and virtual knot cobordisms; Kamada, Kamada (2000), Abstract link diagrams and virtual knots. -/
theorem virtual_links_are_stable_classes_of_links_in_thickened_surfaces :
    (∀ P : SurfaceLink, ∃ (P' : SurfaceLink) (G : GaussDiagramB P'.n),
      P.IsIsotopic P' ∧ P'.HasGaussDiagram G) ∧
    ∃ Φ : Quot SurfaceLink.OrientedStablyEquivalent → (Σ n : ℕ, VirtualLink n),
      (∀ (P : SurfaceLink) (G : GaussDiagramB P.n), P.HasGaussDiagram G →
          ∃ L : VirtualLink P.n, Φ (Quot.mk _ P) = ⟨P.n, L⟩ ∧ G ∈ L.diagrams) ∧
        Function.Bijective Φ :=
  sorry

/-- Every link in a thickened closed oriented surface is stably equivalent to an irreducible one,
and two irreducible links in thickened surfaces which are stably equivalent are isomorphic.  The
uniqueness also holds when, besides stable equivalence, every orientation-preserving diffeomorphism
of pairs is allowed as a move, those which exchange the two boundary surfaces over some components
included: two irreducible links related by these moves differ by one orientation-preserving
diffeomorphism of pairs.

Catalogue: qt-thm-kuperberg-unique-irreducible-representative
Convention: the links are compared as subsets; stabilisations are inverse moves; uniqueness is asserted both for isomorphisms keeping the lower boundary surface below and for the moves widened by all orientation-preserving diffeomorphisms of pairs.
First proved or stated (we believe): Kuperberg (2002), What is a virtual link?. -/
theorem kuperberg_unique_irreducible_representative :
    (∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.StablyEquivalent Q ∧ Q.IsIrreducible) ∧
    (∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible → Q.StablyEquivalent Q' →
      Q.IsIsomorphic Q') ∧
    ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible →
      Relation.EqvGen (fun A B : SurfaceLink => A.StablyEquivalent B ∨
        (A.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
          (B.orientation.prod (Manifold.Orientation.icc 0 1)) A.link.carrier B.link.carrier)
        Q Q' →
      (Q.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
        (Q'.orientation.prod (Manifold.Orientation.icc 0 1)) Q.link.carrier Q'.link.carrier :=
  sorry

end Virtual
