import Canon.Other.Proofs.QuantumGroup.Cluster.XMutation
import Canon.Other.Proofs.Skein.ChekhovFock.Flip
import Canon.Other.Proofs.Skein.ChekhovFock.Inner

/-!
# The quantum flip in a square

In the square of a diagonal exchange the coordinate change of Chekhov and Fock multiplies a side by
a factor that depends only on its skew adjacency number `s` with the exchanged edge, unless that
side occurs twice at a corner of the square; such a side is multiplied by the variable of the
exchanged edge. The rule is stated here in this form for the Chekhov–Fock algebra on all edges and
for Lê's algebra on the interior edges.
-/

namespace Canon.TriangleGluing

variable {E E' F F' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The factor of a quantum flip for the adjacency number `s`: the product
`(1 + κ x) (1 + κ ^ 3 x) ⋯ (1 + κ ^ (2 s - 1) x)` for `s ≥ 0`, and for `s < 0` the inverse of the
product of `|s|` such factors in `x⁻¹`. -/
noncomputable def quantumFlipFactor {D : Type*} [DivisionRing D] [Algebra R D] (κ : Rˣ) (s : ℤ)
    (x : D) : D :=
  if 0 ≤ s then xMutationProd κ s.natAbs x else (xMutationProd κ s.natAbs x⁻¹)⁻¹

/-- `h` is two neighbouring sides of the square at `i`. -/
def IsFoldedSide (G : TriangleGluing E F) (i h : E) : Prop :=
  ∃ k l, G.IsSquare i h h k l ∨ G.IsSquare i h k l h

/--
`IsQuantumFlipMap G G' q e i Φ`: `G'`, its edges named by `e` as those of `G`, is the flip of `G`
at the edge `i`, and `Φ` is the coordinate change of this diagonal exchange. It sends the generator
of the new diagonal to `X_i⁻¹`; that of an edge `h` which is two neighbouring sides of the square
at `i` to `X_i X_h`, as in Cases 3 and 5 of Bonahon and Liu and their inverses; and that of every
other edge `h` to the product of the flip factor with `s = σ h i`, taken in `G`, in `X_i` and, on
its right, `X_h`. The last clause gives Cases 1, 2 and 4 and the sides met once in Case 3, and
fixes the edges off the square.




-/
structure IsQuantumFlipMap (G : TriangleGluing E F) (G' : TriangleGluing E' F') (q : Rˣ)
    (e : E' ≃ E) (i : E)
    (Φ : BasedQuantumTorus.FractionRing q G'.skewAdjacency →ₐ[R]
      BasedQuantumTorus.FractionRing q G.skewAdjacency) : Prop where
  /-- `G'` is the diagonal exchange of `G` at `i`. -/
  isFlip : G.IsFlip (G'.relabel e) i
  /-- The new diagonal goes to the inverse of the old one. -/
  map_diagonal : Φ (G'.fractionGen q (e.symm i)) = (G.fractionGen q i)⁻¹
  /-- A side repeated at a corner of the square is multiplied by the old diagonal. -/
  map_folded : ∀ h, G.IsFoldedSide i h →
    Φ (G'.fractionGen q (e.symm h)) = G.fractionGen q i * G.fractionGen q h
  /-- Every other edge is multiplied by its factor in the old diagonal. -/
  map_of_ne : ∀ h, h ≠ i → ¬ G.IsFoldedSide i h → Φ (G'.fractionGen q (e.symm h)) =
    quantumFlipFactor q (G.skewAdjacency h i) (G.fractionGen q i) * G.fractionGen q h

/--
`IsInnerQuantumFlipMap G G' q e i Θ`: the quantum flip on Lê's algebras `Y^(2)`, which have
generators for the interior edges only. As in `IsQuantumFlipMap`, `G'` is the flip of `G` at `i`;
`Θ` sends the new diagonal to `Y_i⁻¹`, an interior edge `h` that is two neighbouring sides of the
square to `Y_i Y_h`, and each other interior edge `h` to the flip factor with parameter `q ^ 2` and
`s = σ h i` times `Y_h`. It is the restriction of `IsQuantumFlipMap` at the parameter `q ^ 2` to
the interior edges.




-/
structure IsInnerQuantumFlipMap (G : TriangleGluing E F) (G' : TriangleGluing E' F') (q : Rˣ)
    (e : E' ≃ E) (i : E)
    (Θ : G'.InnerChekhovFockField q →ₐ[R] G.InnerChekhovFockField q) : Prop where
  /-- `G'` is the diagonal exchange of `G` at `i`. -/
  isFlip : G.IsFlip (G'.relabel e) i
  /-- The new diagonal goes to the inverse of the old one. -/
  map_diagonal : ∀ (a : G'.interiorEdges) (c : G.interiorEdges), e a = i → (c : E) = i →
    Θ (G'.innerFractionGen q a) = (G.innerFractionGen q c)⁻¹
  /-- A side repeated at a corner of the square is multiplied by the old diagonal. -/
  map_folded : ∀ (a : G'.interiorEdges) (b c : G.interiorEdges), e a = b → (c : E) = i →
    G.IsFoldedSide i b → Θ (G'.innerFractionGen q a) =
      G.innerFractionGen q c * G.innerFractionGen q b
  /-- Every other interior edge is multiplied by its factor in the old diagonal. -/
  map_of_ne : ∀ (a : G'.interiorEdges) (b c : G.interiorEdges), e a = b → (c : E) = i →
    (b : E) ≠ i → ¬ G.IsFoldedSide i b → Θ (G'.innerFractionGen q a) =
      quantumFlipFactor (q ^ 2) (G.skewAdjacency b i) (G.innerFractionGen q c) *
        G.innerFractionGen q b

end Canon.TriangleGluing
