import Canon.Lemmas.FurtherNotions.WebsterWilliamson.DiagramPages

/-!
# The geometric invariant of Webster and Williamson

Webster and Williamson attach to a link diagram `L` a group `G_L` that acts on a product `X_L` of
general linear groups, one for each crossing, and a mixed equivariant sheaf on `X_L`. The pure
pieces of its weight filtration form a complex, whose equivariant hypercohomology is the first page
of the chromatographic spectral sequence. The second page is an invariant of the link.

For the closure of a braid whose strands have the colour one, the matrices have rank two. The
Frobenius map of characteristic two lifts to the complex numbers, and its eigenvalues are the
weights. Up to isomorphism, one may consider matrices of determinant one alone, up to upper
unipotent matrices. They form a complex toric variety, with the action of a torus, and the Frobenius
map squares the coordinates.

## Main definitions

* `WebsterWilliamson.homology n w j k l`: the triply graded invariant of the closure of the braid
  word `w` on `n` strands, all of whose strands have the colour one.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace WebsterWilliamson

open FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable (n : ℕ) (w : List (Fin (n - 1) × Bool))

namespace homology

/-- The Frobenius map of the space of the diagram of a closed braid. -/
abbrev diagramFrobenius : TopCat.of (DiagramSpace w) ⟶ TopCat.of (DiagramSpace w) :=
  TopCat.ofHom DiagramSpace.frobenius

/-- The closed subsets where the matrices of the letters are triangular, with the signs of the
letters. -/
def crossings : List (InvariantClosed (diagramFrobenius n w) × Bool) :=
  List.ofFn fun a ↦ (⟨DiagramSpace.wall a, DiagramSpace.preimage_wall a⟩, (w.get a).2)

/-- The Frobenius map of the toric variety of a braid word with open ends. -/
abbrev braidFrobenius : TopCat.of (OpenBraid w) ⟶ TopCat.of (OpenBraid w) :=
  TopCat.ofHom OpenBraid.frobenius

/-- The closed subsets of the letters in the toric variety, with the signs of the letters. -/
def walls : List (InvariantClosed (braidFrobenius n w) × Bool) :=
  List.ofFn fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩, (w.get a).2)

/-- The derived direct image of the constant sheaf of the closed braid. The hypercohomology with
these coefficients is that of the closed braid. -/
def closureSheaf : DerivedCategory.Plus (FrobeniusSheaf (braidFrobenius n w)) :=
  (directImage (φ := TopCat.ofHom ClosedBraid.frobenius) (TopCat.ofHom ClosedBraid.cut)
    (TopCat.hom_ext (ContinuousMap.ext ClosedBraid.cut_frobenius))).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))

end homology

open homology

/-- The geometric invariant of Webster and Williamson of the closure of a braid word `w` on `n`
strands, all of colour one: the part of index `(j, k, l)` of the second page of the chromatographic
spectral sequence of the diagram. The value is that of a toric model, which is proved isomorphic.

See more: webster-williamson-geometric-construction-colored p.16
See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.25
Convention: labels 1, closed braids, page 2, on a toric model proved isomorphic. Weights over ℂ as in Weber, Weights in the cohomology of toric varieties: F has a map F → φ_*F, φ lifts the Frobenius map, q = 2. D_G(X) is that of the homotopy quotient, W that of the triangles of i and j; all its pieces are pure. σ_i gives u_*, σ_i⁻¹ gives u_!, u the open stratum, shifted by ⟨1⟩ (for m letters degree j + m). In the toric model determinants are moved to 1 and unipotents divided out, and the Frobenius map is x ↦ x^q. -/
def homology (j k l : ℤ) : ModuleCat.{0} ℂ :=
  let M : {M : ModuleCat.{0} ℂ // Nonempty
      (secondPage (crossings n w) (twistedConstant _ w.length) j (j - k) l ≅ M)} :=
    ⟨secondPage (walls n w) (closureSheaf n w) (j + w.length) (j - k + w.length) l,
      FurtherNotions.WebsterWilliamson.nonempty_secondPage_diagram_iso w _ _ _ _ _⟩
  M.1

end WebsterWilliamson
