/-
The rectangles counted by a blocked grid differential, and the generators to which they lead.
-/
import Canon.Grid.Homology
import Canon.Grid.State

/-!
# Rectangles counted by a blocked grid differential

Let `G` be a grid diagram of grid number `n`.  The generators of its grid complexes are the
products `U^m x` of a grid state `x` and a monomial with exponent vector `m`, recorded as the pair
`(x, m)`.  The differential of such a complex is a sum over rectangles on the torus: an empty
rectangle `r` from `x` to `y` takes `U^m x` to `U^m y`, multiplied by the variable of every `O`
that `r` contains.

In the associated graded complexes the markings `X` are *blocked*: a rectangle that contains one
of them is not counted.  Setting the variable of an `O` equal to zero blocks this `O` as well.

## Main definitions

* `Published.GridHomology.IsCounted`: the empty rectangles that contain no blocked marking.
* `Published.GridHomology.across`: the generator reached from a generator through a rectangle.
-/

namespace Published.GridHomology

open Grid

variable {n : ℕ}

/-- An empty rectangle `r` of the torus of the grid diagram `G` is *counted* by the differential
of the associated graded grid complex in which the variables of the `O`s of the columns in `Z` are
set to zero: the rectangle contains none of the markings `X`, and none of the markings `O` of a
column in `Z`.  That `r` is an empty rectangle means that it leaves a grid state, which has points
at its lower left and its upper right corner and no point in its interior.

* If `Z` consists of all columns, these are the rectangles counted by the tilde version, in which
  every marking is blocked.
* If `Z` contains one column of every component of the link, they are those of the hat version.
* If `Z` is empty, they are those of the minus version, in which only the `X`s are blocked.

See more: most-combinatorial-link-floer p.10
See more: most-combinatorial-link-floer p.11
See more: manolescu-ozsvath-sarkar-combinatorial p.4
Convention: `Z` is any set of columns, the column of an `O` naming it; the source sets to zero the variables of all the `O`s or of one `O` on each component. -/
def IsCounted (G : Diagram n) (Z : Finset (Fin n)) (r : EmptyRectB n) : Prop :=
  (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i ∈ Z, r.rect.chain (i, G.O i) = 0

instance (G : Diagram n) (Z : Finset (Fin n)) : DecidablePred (IsCounted G Z) := fun _ => by
  unfold IsCounted; infer_instance

/-- The generator reached from a generator `U^m x` of the grid complex, given as the pair
`g = (x, m)`, through a rectangle `r` that leaves the state `x`.  Its state is the one to which `r`
connects `x`: the points of `x` on the two vertical sides of `r` exchange their rows, and the other
points stay.  Its exponent vector is that of `g`, raised by one at the column of every `O` that
lies in `r`.  If the differential counts `r`, this generator is, up to sign, the term of `r` in the
differential of `U^m x`.

See more: most-combinatorial-link-floer p.3
See more: manolescu-ozsvath-sarkar-combinatorial p.3
Convention: the rectangle need not be empty; for a rectangle whose lower left and upper right corners are not points of the state, outside the source's domain, the same formula is used. -/
def across (G : Diagram n) (r : RectB n) (g : State n × (Fin n → ℕ)) : State n × (Fin n → ℕ) :=
  (g.1 * Equiv.swap r.left r.right, g.2 + G.rectExponent r)

end Published.GridHomology
