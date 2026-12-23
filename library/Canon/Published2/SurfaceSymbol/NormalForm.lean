/-
Symbols of nonorientable closed surfaces: the boundary words of polygons in normal form.
-/
import Canon.Geometry.Manifold.FlatConnection.Moduli

/-!
# Normal forms of symbols of closed surfaces

A closed surface arises from a polygon by gluing its sides in pairs.  Its symbol is the word that
is read along the boundary of the polygon: every pair of sides has a letter, and a side counts
with the sign `true` if the boundary runs along it in the direction of its letter and with the
sign `false`, the inverse letter, if it runs against it.  Such words are lists of signed letters,
as for free groups, and `FreeGroup.mk` turns the symbol into the relator of the fundamental group.

The symbol of an orientable surface in normal form is `FlatConnection.surfaceWord`.

## Main definitions

* `Published2.SurfaceSymbol.crosscapWord n`: the symbol of the sum of `n` projective planes.
* `Published2.SurfaceSymbol.kleinWord m`: the symbol of the sum of `m` tori and a Klein bottle.
-/

namespace Published2.SurfaceSymbol

/-- The symbol `a₁a₁a₂a₂…aₙaₙ` of the connected sum of `n` projective planes, the normal form of
the symbol of a nonorientable closed surface: a word in the letters `a₁, …, aₙ` in which each
letter stands twice in a row, both times with the sign plus.

As an element of the free group, `FreeGroup.mk (crosscapWord n)`, it is the relator
`a₁²a₂²…aₙ²` of the fundamental group of the surface.

Original citation: Massey, Algebraic Topology.
See more: Gallier, The Classification Theorem for Compact Surfaces and a Detour on Fractals,
arXiv:0805.0562, Definition 5.2.4 (II), case q = 0; Ranicki, Algebraic and Geometric Surgery,
Definition 4.31; Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405
Convention: the letters are the numbers below `n`; for `n = 0`, which the source leaves out, the word is empty. -/
def crosscapWord (n : ℕ) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun i => [(i, true), (i, true)]

/-- The symbol `a₁b₁a₁⁻¹b₁⁻¹…aₘbₘaₘ⁻¹bₘ⁻¹ xyx⁻¹y` of the connected sum of `m` tori and a Klein
bottle: the product of the commutators of the `m` pairs of letters `aᵢ`, `bᵢ`, followed by the
symbol `xyx⁻¹y` of the Klein bottle in two further letters.

See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Theorem 5.3.4; Friedl, Algebraic topology I-VI
Convention: the letters of the tori are those of `FlatConnection.surfaceWord m`, and `x` and `y` are the further letters `0` and `1`; for `m = 0` it is the symbol of the Klein bottle. -/
def kleinWord (m : ℕ) : List (((Fin m × Fin 2) ⊕ Fin 2) × Bool) :=
  (FlatConnection.surfaceWord m).map (Prod.map Sum.inl id) ++
    [(Sum.inr 0, true), (Sum.inr 1, true), (Sum.inr 0, false), (Sum.inr 1, true)]

end Published2.SurfaceSymbol
