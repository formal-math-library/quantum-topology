import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Signs comparing an orientation with an order of the vertices

Let `K` be a simplicial complex with an orientation `ω` in dimension `n + 1` and a total order
`o` on its vertices, as for an ordered oriented combinatorial `(n + 1)`-manifold; the order need
not be related to the orientation. Listing the vertices of a simplex in increasing order orients
it, and two signs compare this orientation with the one that `ω` gives: the sign `ε_o(μ)` of an
`(n + 1)`-simplex `μ`, and the sign `μ_o(κ)` of an `n`-simplex `κ` contained in `μ`.

* `Geometry.SimplicialComplex.Orientation.orderSigns`: the pair `(ε_o, μ_o)`.
-/

universe u

namespace Geometry.SimplicialComplex.Orientation

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices]

/-- The sign `ε_o(μ)` of an `n`-simplex `μ` of a complex with an orientation `ω` in dimension `n`
and a total order `o` on its vertices: the value of `ω` on the list of the vertices of `μ` in
increasing order. It is `1` when the orientation of `μ` is the one that this list represents, and
`-1` when it is the opposite one. -/
def orderSigns.epsilon {n : ℕ} (ω : K.Orientation n) (μ : K.Simplices n) : ℤ :=
  ω.toFun fun i => (μ.1.orderEmbOfFin μ.2.2 i : E)

/-- The sign `μ_o(κ)` of an `n`-simplex `κ` contained in an `(n + 1)`-simplex `μ` of a complex
with an orientation `ω` in dimension `n + 1` and a total order `o` on its vertices. Let
`v₀ < … < vₙ₊₁` be the vertices of `μ` and let `vᵢ` be the one that is not in `κ`. The
orientation `ε_o(μ) ⟨v₀, …, vₙ₊₁⟩` of `μ` induces the orientation
`(-1)ⁱ ε_o(μ) ⟨v₀, …, vᵢ₋₁, vᵢ₊₁, …, vₙ₊₁⟩` on `κ`, and the sign is `(-1)ⁱ ε_o(μ)`: it is `1` when
this induced orientation is the one that the increasing list of the vertices of `κ` represents,
and `-1` when it is the opposite one. For `κ` not contained in `μ` it is `0`. -/
def orderSigns.mu {n : ℕ} (ω : K.Orientation (n + 1)) (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) : ℤ :=
  ∑ i : Fin (n + 2), if κ.1 ⊆ μ.1 ∧ μ.1.orderEmbOfFin μ.2.2 i ∉ κ.1 then
    (-1) ^ (i : ℕ) * orderSigns.epsilon ω μ else 0

/-- The signs `(ε_o, μ_o)` that compare an orientation `ω` in dimension `n + 1` of a complex
with a total order `o` on its vertices. The first, `ε_o(μ)` for an `(n + 1)`-simplex `μ`, is `1`
when the orientation of `μ` is the one of the list of its vertices in increasing order, and `-1`
when it is the opposite one. The second, `μ_o(κ)` for an `n`-simplex `κ` contained in `μ`, is
`1` when the orientation that `κ` gets as a face of `μ` is the one of the increasing list of the
vertices of `κ`, and `-1` when it is the opposite one; an `(n + 1)`-simplex with the orientation
`⟨v₀, …, vₙ₊₁⟩` induces `(-1)ⁱ ⟨v₀, …, vᵢ₋₁, vᵢ₊₁, …, vₙ₊₁⟩` on its face opposite to `vᵢ`.

Convention: the source defines `μ_o(κ)` for `κ` contained in `μ`; for any other `κ` it is `0`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.86
See more: douglas-reutter-fusion-2-categories-4-manifolds p.63 -/
def orderSigns {n : ℕ} (ω : K.Orientation (n + 1)) :
    (K.Simplices (n + 1) → ℤ) × (K.Simplices (n + 1) → K.Simplices n → ℤ) :=
  (orderSigns.epsilon ω, orderSigns.mu ω)

end Geometry.SimplicialComplex.Orientation
