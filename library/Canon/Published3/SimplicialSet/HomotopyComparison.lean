import Canon.Lemmas.Links3.SimplicialSet.RealizedSimplex

/-!
# From simplicial homotopy classes to the homotopy groups of the realization

Let `x` be a vertex of a simplicial set `X`. The simplicial homotopy set `πₙ(X, x)` consists of the
maps `(Δ[n], ∂Δ[n]) ⟶ (X, x)`, the elements of Mathlib's `SSet.PtSimplex X n x`, up to simplicial
homotopy relative to the boundary. The geometric realization of such a map represents an element of
the homotopy group `πₙ(|X|, x)`.

## Main definitions

* `Published3.simplicialHomotopyToTop X n x`: the map `πₙ(X, x) → πₙ(|X|, x)`.
-/

universe u

open CategoryTheory Simplicial SSet
open scoped Topology

noncomputable section

namespace Published3

/-- The map from the simplicial homotopy set `πₙ(X, x)` of a simplicial set `X` with base vertex `x`
to the homotopy group `πₙ(|X|, x)` of its geometric realization. The class of a map `f : Δ[n] ⟶ X`
that sends the boundary to `x` goes to the class of the realization of `f`, a map of the standard
`n`-simplex to `|X|` that sends the boundary to the point `x`.

See more: hopkins-singer-quadratic-functions p.83
Convention: the elements of `πₙ(|X|, x)` are classes of maps of the `n`-cube, which is mapped onto the simplex by `t ↦ (1 - t₁, t₁ (1 - t₂), …, t₁ ⋯ tₙ₋₁ (1 - tₙ), t₁ ⋯ tₙ)` in barycentric coordinates. -/
def simplicialHomotopyToTop (X : SSet.{u}) (n : ℕ) (x : X _⦋0⦌) :
    RelativeMorphism.HomotopyClass (boundary n) (Subcomplex.ofSimplex x)
      (SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩) → π_ n |X| (realizationPoint x) :=
  Quot.lift
    (fun f : X.PtSimplex n x => Quotient.mk _
      ⟨(simplexMap (yonedaEquiv f.map)).comp (SimplexCube.cubeSimplex n),
        fun _ ht => simplexMap_cubeSimplex f ht⟩)
    fun _ _ ⟨h⟩ => Quotient.sound (homotopicRel_simplexMap h)

end Published3
