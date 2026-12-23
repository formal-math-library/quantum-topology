/-
Crosscaps added to spanning surfaces of links.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Topology.CompactMoebiusBand

/-!
# Adding a crosscap to a spanning surface

A small half-twisted band, attached to the boundary of a spanning surface at two neighbouring
places, changes the boundary link by an isotopy only.  Together with isotopies and tubes these
crosscaps relate all spanning surfaces of a link (Gordon and Litherland).

## Main definition

* `Published3.IsCrosscapAddition j L F L' F'`: the spanning surface `F'` of the link `L'` arises
  from the spanning surface `F` of the link `L` by adding a crosscap at the component `j`.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The spanning surface `F'` of the link `L'` arises from the spanning surface `F` of the link `L`
by **adding a crosscap** at the component `j`, that is, by attaching a small half-twisted band to
the boundary of `F` there.  In some chart `φ` of space the surface `F` is a half-plane with the
component `j` as its edge, and `K` is a convex body in the range of the chart around a point of the
edge. The part of `F` in `K` is a half-disc; the surface `F'` has a Möbius band in its place and
agrees with `F` outside `K`.  The link `L'` is isotopic to `L`, so that the arc of its component
`j` in `K` is not knotted.

See more: standard notion (Yasuhara, An elementary proof for that all unoriented spanning surfaces of a link
are related by attaching/deleting tubes and Möbius bands, arXiv:1307.5388, Section 1, move (2),
Figure 1(2) (after Gordon, Litherland, 1978))
Convention: the half twist of the band may be right-handed or left-handed. -/
def IsCrosscapAddition {n : ℕ} (j : Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F' : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  L.IsSpanningSurface F ∧ L'.IsSpanningSurface F' ∧ L.IsotopicB L' ∧
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
      φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ Set.range (L j)) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
      ∃ K ⊆ φ.target, IsCompact K ∧ Convex ℝ K ∧ (∃ y ∈ interior K, y 0 = 0 ∧ y 1 = 0) ∧
        F' \ φ.symm '' K = F \ φ.symm '' K ∧
        Nonempty (↥(F' ∩ φ.symm '' K) ≃ₜ CompactMoebiusBand)

end Published3
