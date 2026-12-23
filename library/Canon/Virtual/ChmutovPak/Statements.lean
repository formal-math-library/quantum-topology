/-
The theorem of Chmutov and Pak.
-/
import Canon.Combinatorics.RibbonGraph.SignedBollobasRiordan
import Canon.Virtual.KauffmanBracket
import Canon.Virtual.RibbonGraph
import Mathlib.Algebra.Field.Basic

/-!
# The Kauffman bracket of checkerboard colourable virtual links

The theorem of Chmutov and Pak: the three-variable bracket of a checkerboard colourable virtual
link diagram is an evaluation of the signed Bollobás–Riordan polynomial of the ribbon graph of
its black regions.
-/

namespace Virtual.LinkDiagram

/-- Let `D` be a checkerboard colourable virtual link diagram, `χ` a colouring and `G` the ribbon
graph of its black regions, with the signs of its edges.  Then
`[D](A, B, d) = A ^ r(G) * B ^ n(G) * d ^ (k(G) - 1) * R_G(B d / A, A d / B, 1 / d)`.
As `R_G` has half-integral powers of its first two arguments, the variables are written as
squares `A = a ^ 2`, `B = b ^ 2`, `d = c ^ 2` of non-zero elements of any field, and the square
roots taken are `b c / a` and `a c / b`, whose product is `d`.

Catalogue: qt-thm-w-chmutovpak-kauffman-bracket-of-checkerboard-colo
First proved or stated (we believe): Chmutov, Pak (2004), The Kauffman bracket and the Bollobás–Riordan polynomial of ribbon graphs [diagrams on surfaces]; Chmutov, Pak (2007), The Kauffman bracket of virtual links and the Bollobás–Riordan polynomial [virtual links]. -/
theorem bracketABd_eq_signedBollobasRiordan (D : LinkDiagram) (χ : Fin D.code.numCrossings × ZMod 4 → Bool)
    (hχ : D.IsCheckerboardColouring χ) (K : Type*) [Field K] (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let G := D.ribbonGraph χ hχ
    let A := a ^ 2
    let B := b ^ 2
    let d := c ^ 2
    (D.bracketABd.coeff.sum fun e m => (m : K) * (A ^ e.1.1 * B ^ e.1.2 * d ^ e.2)) =
      A ^ G.underlyingGraph.rank Set.univ * B ^ G.underlyingGraph.nullity Set.univ *
        d ^ ((G.underlyingGraph.numComponentsB : ℤ) - 1) *
        ((G.signedBollobasRiordan (D.negativeEdges χ hχ)).coeff.sum fun e m =>
          (m : K) * ((b * c / a) ^ e.1.1 * (a * c / b) ^ e.1.2 * (1 / d) ^ e.2)) :=
  sorry

end Virtual.LinkDiagram
