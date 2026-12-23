/-
The bead calculus of a link diagram at a trace on every component.
-/
import Canon.Hennings.Bead

/-!
# The bead calculus at traces

Let `H` be a ribbon Hopf algebra with universal R-matrix `∑ j, s j ⊗ t j`, antipode `S` and
balancing group-like element `G`.  A *state* of a diagram of a link in the plane, with a direction
and a base point on every component, is a choice of a term `j` of the R-matrix at every crossing.
In a state every passage of a component through a crossing carries a bead.  The beads of a
component are slid to its base point, where they are multiplied together with a power of `G`.
This is the element that the component has in the universal invariant of the diagram.  A trace
`τ` on `H`, a linear form with `τ (x y) = τ (y x)`, is applied to it; the numbers of the
components are multiplied and summed over the states.

The diagram enters through its rotational Gauss code, as in `Hennings.bracket`.

## Main definitions

* `Published3.componentElement k G s t pos f W l`: the element of one component in the state `f`.
* `Published3.beadValue τ G s t pos W code`: the state sum with the trace `τ i` on the
  component `i`.
-/

namespace Published3

variable (k : Type*) {H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {m : ℕ}

/-- The element of `H` that a component of a link diagram has in the state `f`, which gives every
crossing `c` a term `f c` of the R-matrix `∑ j, s j ⊗ t j`: the product
`G ^ (-W) * x_r * ⋯ * x_1`, where `W` is the Whitney degree of the component, `G` the balancing
element, and `x_1, …, x_r` are the beads that the component meets from its base point on.

The list `l` has one entry `(c, o, h)` for every passage, in the order met: the component goes
through the crossing `c`, over it if `o` is true and under it otherwise, after `h` half-turns of
its tangent.  The bead is `S ^ h` of `t (f c)` for an overpassage, and for an underpassage `S ^ h`
of `s (f c)` if the crossing is negative and of `S (s (f c))` if it is positive.  A crossing is
called positive, `pos c`, when it is so after both its strands are turned upwards.

See more: L. H. Kauffman and D. E. Radford, Invariants of 3-manifolds derived from finite dimensional Hopf algebras (1995)
Convention: a positive crossing (strands up) carries `R⁻¹ = (S ⊗ id) R`; later beads stand to the left; a counterclockwise circle has Whitney degree `1` and the element `G⁻¹`; `G` is any unit and `s`, `t` are any elements of `H`, the source takes the balancing element and a universal R-matrix. -/
def componentElement (G : Hˣ) (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι) (W : ℤ)
    (l : List (Fin m × Bool × ℤ)) : H :=
  ↑(G ^ (-W)) * Hennings.word k G s t pos f l

variable {k}

/-- The value of a link diagram with `n` components and `m` crossings at the traces
`τ 0, …, τ (n - 1)` of `H`, one for each component: the sum over all states `f` of the products
`∏ i, τ i (x i)`, where `x i` is the element of the component `i` in the state `f`
(`Published3.componentElement`).  The diagram is given by its rotational Gauss code: the types
`pos` of the crossings, the Whitney degrees `W i` and the lists `code i` of the passages.

With the trace `x ↦ λ (G x)` of a right integral `λ` on every component this is Hennings'
evaluation of the diagram.  The traces of the actions on `H`-modules give a value of the link
coloured by these modules.

See more: L. H. Kauffman and D. E. Radford, Invariants of 3-manifolds derived from finite dimensional Hopf algebras (1995)
Convention: crossings, order of the beads and Whitney degrees as in `Published3.componentElement`, so the counterclockwise circle has the value `τ (G⁻¹)`; the components may have different traces; not normalised; `τ` may be any linear forms, the value being independent of the base points for traces. -/
def beadValue [Fintype ι] {n : ℕ} (τ : Fin n → H →ₗ[k] k) (G : Hˣ) (s t : ι → H)
    (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) : k :=
  ∑ f : Fin m → ι, ∏ i, τ i (componentElement k G s t pos f (W i) (code i))

end Published3
