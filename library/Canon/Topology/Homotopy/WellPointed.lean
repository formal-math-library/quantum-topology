import Canon.Topology.Homotopy.HCofibration
import Canon.Topology.Homotopy.NDRPair
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

universe u w

open CategoryTheory

namespace TopPair

/-- The pairs `(X, A)` of Davis–Kirk's category `K₂`: `X` is a compactly generated weak
Hausdorff space and `(X, A)` is an NDR pair (a representation `(h, u)` exists). `A = ∅` is
allowed.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
def isNDRPair : ObjectProperty TopPair.{u} := fun P ↦
  CompactlyGeneratedSpace P.fst ∧ WeakHausdorffSpace.{u} P.fst ∧
    Nonempty (ContinuousMap.NDRPair (Set.range P.map))

end TopPair

/-- Davis–Kirk's category `K₂` of NDR pairs: the full subcategory of pairs of spaces on the NDR
pairs `(X, A)` with `X` compactly generated (weak Hausdorff), `A = ∅` allowed. The morphisms are
the maps of pairs.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
abbrev NDRPairCat : Type (u + 1) :=
  TopPair.isNDRPair.{u}.FullSubcategory

namespace PointedCGWHTop

/-- The objects of `K*`: the compactly generated based spaces `(X, x₀)` whose basepoint is
nondegenerate, i.e. `{x₀} → X` is a cofibration (an h-cofibration of the closed point `x₀`).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.31.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 (spaces as in Ch. 5); Miller, Lectures
on Algebraic Topology, Definition 44.2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.1.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 (spaces as in Ch. 5); Miller, Lectures
on Algebraic Topology, Definition 44.2.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 5.3.1;
Definition 1.1.1(iv); Schwede, Global homotopy theory, arXiv:1802.09382; Mandell–May, Equivariant
orthogonal spectra and S-modules.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
def isWellPointed : ObjectProperty PointedCGWHTop.{u, w} := fun X ↦
  IsWellPointed (X.hom.hom PUnit.unit : X.right.obj.toTop)

end PointedCGWHTop

/-- The category `K*` of well-pointed compactly generated spaces (May–Ponto's `T`): compactly
generated weak Hausdorff spaces with a nondegenerate basepoint, and all basepoint-preserving
continuous maps.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.31.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 (spaces as in Ch. 5); Miller, Lectures
on Algebraic Topology, Definition 44.2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.1.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3 (spaces as in Ch. 5); Miller, Lectures
on Algebraic Topology, Definition 44.2.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 5.3.1; May, A
Concise Course in Algebraic Topology.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
abbrev WellPointedCGWHTop : Type (w + 1) :=
  PointedCGWHTop.isWellPointed.{u, w}.FullSubcategory

namespace PointedTopCat

variable {J : Type u} (X : J → PointedTopCat.{u})

/-- The wedge sum `⋁ⱼ Xⱼ` of a family of based spaces: the quotient of `∗ ⊔ ∐ⱼ Xⱼ` by
`∗ ∼ xⱼ` for every basepoint `xⱼ`, based at `∗`. For two spaces this is `X ∨ Y`. The wedge of
the empty family is the point (see
`PointedTopCat.Sanity.subsingleton_iWedge_of_isEmpty`).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.10.
See more: Friedl, Algebraic topology I-VI, §18.7, Definition.
See more: Friedl, Algebraic Topology I–VI, §18.7, Definition (1).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Friedl, Algebraic topology I - VI, §18.7, Definition (1); Asok–Østvær, A^1-homotopy theory
and contractible varieties, arXiv:1903.07851.
See more: May, A concise course in algebraic topology, Ch. 8 §1, unnumbered, prose (p. 57).
Catalogue: ht-def-wedge-sum. -/
def iWedge : PointedTopCat.{u} :=
  of (Quot fun a b : PUnit.{u + 1} ⊕ Σ j, (X j).right ↦
      a = .inl ⟨⟩ ∧ ∃ j, b = .inr ⟨j, (X j).pt⟩) (Quot.mk _ (.inl ⟨⟩))

/-- The based inclusion `Xⱼ → ⋁ⱼ Xⱼ` of the summand `j`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.10.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §18.7, Definition.
See more: Friedl, Algebraic Topology I–VI, §18.7, Definition (1).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Friedl, Algebraic topology I - VI, §18.7, Definition (1); Asok–Østvær, A^1-homotopy theory
and contractible varieties, arXiv:1903.07851.
See more: May, A concise course in algebraic topology, Ch. 8 §1, unnumbered, prose (p. 57).
Catalogue: ht-def-wedge-sum. -/
def iWedge.ι (j : J) : X j ⟶ iWedge X :=
  Under.homMk (TopCat.ofHom ⟨fun x ↦ Quot.mk _ (.inr ⟨j, x⟩),
      continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩)
    (by ext ⟨⟩; exact (Quot.sound ⟨rfl, j, rfl⟩).symm)

/-- The inclusion `ιⱼ` sends `x ∈ Xⱼ` to the class of `x` in the wedge.

See more: Friedl, Algebraic Topology I–VI, §18.7, Definition (1).
Catalogue: ht-def-wedge-sum. -/
@[simp]
lemma iWedge.ι_apply (j : J) (x : (X j).right) :
    (iWedge.ι X j).right.hom x = Quot.mk _ (.inr ⟨j, x⟩) :=
  rfl

end PointedTopCat
