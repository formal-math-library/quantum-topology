import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Canon.Other.Proofs.TQFT.FiniteGauge.CochainPullback

/-!
# The Dijkgraaf–Witten state sum of a triangulated three-manifold

Flat colourings of the edges of an ordered simplicial complex by a group, and the state sum of a
three-cochain on a finite group over the signed tetrahedra of an oriented three-dimensional
complex.
-/

noncomputable section

open Additive

namespace Canon.FiniteGauge

universe u v

variable {V : Type v} [DecidableEq V]

/-- A flat `G`-colouring of the edges of an ordered simplicial complex: an element `g a b` of `G`
for each edge from `a` to a later vertex `b`, with `g a b * g b c = g a c` on every triangle
`a < b < c`.


-/
structure FlatColouring (G : Type u) [Group G] (K : OrderedSimplicialComplex V) where
  /-- The element carried by an edge. -/
  edge : K.Simplex 1 → G
  /-- The two short sides of a triangle compose to the long one. -/
  flat : ∀ t : K.Simplex 2,
    edge (t.edge 0 1 (by decide)) * edge (t.edge 1 2 (by decide)) = edge (t.edge 0 2 (by decide))

variable [Finite V]

/-- A finite complex has finitely many colourings by a finite group. -/
instance (G : Type u) [Group G] [Finite G] (K : OrderedSimplicialComplex V) :
    Finite (FlatColouring G K) :=
  Finite.of_injective FlatColouring.edge fun a b h ↦ by cases a; cases b; cases h; rfl

/-- The weight of a flat colouring for a choice of signs on the tetrahedra: the product over the
tetrahedra of the cochain at the elements of the edges `01`, `12`, `23`, with exponent the sign. -/
def FlatColouring.weight {G : Type} [Group G] {K : OrderedSimplicialComplex V}
    (g : FlatColouring G K) (f : CircleCochain G 3) (sign : K.Simplex 3 → ℤˣ) : Circle :=
  toMul (∑ t : K.Simplex 3, (sign t : ℤ) •
    f ![g.edge (t.edge 0 1 (by decide)), g.edge (t.edge 1 2 (by decide)),
      g.edge (t.edge 2 3 (by decide))])

/-- The 0-simplices of a complex are its vertices. -/
theorem card_zeroSimplices (K : OrderedSimplicialComplex V) :
    Nat.card (K.Simplex 0) = Nat.card V :=
  Nat.card_eq_of_bijective (fun s : K.Simplex 0 => s.1 0)
    ⟨fun s t h => Subtype.ext (funext fun i => by rwa [Fin.fin_one_eq_zero i]),
      fun v => ⟨⟨fun _ => v, fun i j h => absurd h (by omega), by
        rw [Finset.image_const Finset.univ_nonempty]; exact K.singleton_mem v⟩, rfl⟩⟩

/-- The state sum of Dijkgraaf and Witten: over the flat colourings of an oriented triangulated
three-manifold, the sum of the products of `f (g₀₁, g₁₂, g₂₃) ^ ±1` over the tetrahedra, divided
by the order of the group to the power of the number of vertices, that is of 0-simplices.


-/
def stateSum {G : Type} [Group G] [Finite G] (f : CircleCochain G 3)
    (T : OrientedSingularManifold V) : ℂ :=
  ((Nat.card G : ℂ) ^ Nat.card (T.Simplex 0))⁻¹ *
    ∑ᶠ g : FlatColouring G T.toOrderedSimplicialComplex, (g.weight f T.sign : ℂ)

end Canon.FiniteGauge

end
