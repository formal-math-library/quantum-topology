/-
The maps of grid complexes that belong to a commutation of two columns: pentagons and hexagons.
-/
import Canon.Grid.Complex
import Canon.Grid.SignAssignment
import Canon.Grid.State
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The chain map and the homotopy of a commutation

Let the grid diagram `H` arise from `G` by the commutation of two adjacent columns.  Both diagrams
are drawn on one torus: the decorations stay where they are, and the vertical circle `β` that
separates the two columns of `G` is replaced by a circle `γ` that separates them in `H`.  The
circles `β` and `γ` meet in two points `a` and `b`.  The count of the pentagons with a corner at `a`
is a map from the grid complex of `G` to the grid complex of `H`, and the count of the hexagons with
corners at `a` and `b` is an endomorphism of the grid complex of `G`.

Pentagons and hexagons have one side that follows `β` and `γ`.  Straightening this side to `β` turns
them into rectangles of `G`, by which they are recorded here.

## Main definitions

* `Published3.GridCommutation G`: a commutation of two columns of `G`, with the rows of the points
  `a` and `b`; in the diagram `H` these columns have exchanged their decorations.
* `Published3.GridCommutation.IsPentagon` and `Published3.GridCommutation.pentagonMap`: the empty
  pentagons from `G` to `H` and their signed count.
* `Published3.GridCommutation.IsHexagon` and `Published3.GridCommutation.hexagonMap`: the empty
  hexagons of `G` and their signed count.
-/

namespace Published3

open Grid (InArc EmptyRectB SignAssignment State)

variable {n : ℕ}

/-- A commutation of the adjacent columns `left` and `right = left + 1` of the grid diagram `G`,
drawn on the torus.  The vertical circle `β` between the two columns, which has the number `right`,
is replaced by a circle `γ` that passes the decorations of the column `left` on their left and those
of the column `right` on their right.  The two circles meet in two points: `a`, at the bottom of the
row `a`, and `b`, at the bottom of the row `b`.  Going up from `a` to `b` one passes the decorations
of the column `right`, and going up from `b` to `a` those of the column `left`.

See more: most-combinatorial-link-floer p.12
Convention: the row r is the strip between the horizontal circles r and r + 1; the source lets β and γ meet anywhere off the horizontal circles, here they meet just above such a circle, below the decorations of the row. -/
structure GridCommutation (G : Grid.Diagram n) where
  /-- The left one of the two columns. -/
  left : Fin n
  /-- The right one of the two columns, whose left side lies on the circle `β`. -/
  right : Fin n
  right_eq : (right : ℕ) = left + 1
  /-- The row of the meeting point above which `γ` runs to the right of `β`. -/
  a : Fin n
  /-- The row of the meeting point above which `γ` runs to the left of `β`. -/
  b : Fin n
  O_right : InArc a b (G.O right)
  X_right : InArc a b (G.X right)
  O_left : InArc b a (G.O left)
  X_left : InArc b a (G.X left)

namespace GridCommutation

variable {G : Grid.Diagram n}

/-- The empty pentagons from the grid states of `G` to those of `H`, each recorded by the empty
rectangle `r` of `G` into which it is straightened.  One vertical side of a pentagon runs along `γ`
and `β`, with a corner at their meeting point `a`; so one vertical side of `r` lies on `β`, and this
side passes the point `a`.  The pentagon starts at the grid state at which `r` starts.  It ends at
the grid state of `H` with the number of the one at which `r` ends, the circle `γ` having the number
of `β`.

See more: most-combinatorial-link-floer p.13
See more: most-combinatorial-link-floer p.39 -/
def IsPentagon (c : GridCommutation G) (r : EmptyRectB n) : Prop :=
  (r.rect.left = c.right ∨ r.rect.right = c.right) ∧ InArc r.rect.bottom r.rect.top c.a

instance (c : GridCommutation G) (r : EmptyRectB n) : Decidable (c.IsPentagon r) := by
  unfold IsPentagon; infer_instance

/-- The map `Φ_βγ` from the grid complex of `G` to the grid complex of the commuted diagram `H`, for
a sign assignment `S`: a grid state `x` goes to the sum, over the empty pentagons `p` that start at
`x`, of `ε(p) · U_1^{O_1(p)} ⋯ U_n^{O_n(p)} · y`, where `y` is the grid state of `H` at which `p`
ends and `O_i(p)` is the number of times the `i`-th `O` appears in `p`.  The sign `ε(p)` is the one
that `S` gives to the rectangle `r` into which `p` is straightened if `p` lies to the left of its
side along `β` and `γ`, and the opposite sign if `p` lies to the right.

The `O` of the column `left` lies between `γ` and `β`, and `p` contains it if its row is one of the
rows of `r` above the point `a`: there the side of `p` is `γ` if `p` lies to the right, and `β` if
it lies to the left.  The `O` of the column `right` lies between `β` and `γ`, and `p` contains it if
its row is one of the rows of `r` below `a`.  The other `O`s appear in `p` as in `r`.

In the complex of a diagram the variable `U_i` belongs to the `O` of the column `i`.  The `O`s of
the two columns change places, so the map is linear along the exchange of their two variables.

See more: most-combinatorial-link-floer p.39
See more: most-combinatorial-link-floer p.14
Convention: the variables are numbered by the columns of each diagram, so the map takes the variables of the two exchanged columns to each other; k is any commutative ring. -/
noncomputable def pentagonMap (c : GridCommutation G) (k : Type*) [CommRing k]
    (S : SignAssignment n) :
    (State n →₀ MvPolynomial (Fin n) k)
      →ₛₗ[(MvPolynomial.rename (R := k) (Equiv.swap c.left c.right)).toRingHom]
      (State n →₀ MvPolynomial (Fin n) k) :=
  (Finsupp.mapRange.linearMap
      (MvPolynomial.rename (R := k) (Equiv.swap c.left c.right)).toRingHom.toSemilinearMap).comp
    (Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ c.IsPentagon r),
        Finsupp.single r.tgt
          ((((if r.rect.right = c.right then S.sign r else -S.sign r : ℤˣ) : ℤ) :
              MvPolynomial (Fin n) k) *
            ∏ m : Fin n, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
              (if m = c.left then if InArc c.a r.rect.top (G.O m) then 1 else 0
                else if m = c.right then if InArc r.rect.bottom c.a (G.O m) then 1 else 0
                else r.rect.chain (m, G.O m)).toNat))

/-- The empty hexagons between grid states of `G`, each recorded by the empty rectangle `r` of `G`
into which it is straightened.  One vertical side of a hexagon runs along `β`, then along `γ` from
one meeting point to the other and then along `β` again, with corners at `a` and `b`; so one
vertical side of `r` lies on `β` and passes both points.  For the angles at `a` and `b` to be less
than straight, a left side passes first `a` and then `b`, going up, and a right side first `b` and
then `a`.

See more: most-combinatorial-link-floer p.14
See more: most-combinatorial-link-floer p.15 -/
def IsHexagon (c : GridCommutation G) (r : EmptyRectB n) : Prop :=
  (r.rect.left = c.right ∧ InArc r.rect.bottom c.b c.a ∧ InArc r.rect.bottom r.rect.top c.b) ∨
    r.rect.right = c.right ∧ InArc r.rect.bottom c.a c.b ∧ InArc r.rect.bottom r.rect.top c.a

instance (c : GridCommutation G) (r : EmptyRectB n) : Decidable (c.IsHexagon r) := by
  unfold IsHexagon; infer_instance

/-- The map `H_βγβ` from the grid complex of `G` to itself, for a sign assignment `S`: a grid state
`x` goes to the sum, over the empty hexagons `h` that start at `x`, of
`S(r) · U_1^{O_1(h)} ⋯ U_n^{O_n(h)} · y`, where `y` is the grid state at which `h` ends, `r` is the
rectangle into which `h` is straightened, and `O_i(h)` is the number of times the `i`-th `O` appears
in `h`.  The `O`s of the two exchanged columns appear in no hexagon, and the others appear in `h` as
in `r`.

See more: most-combinatorial-link-floer p.40
See more: most-combinatorial-link-floer p.15 -/
noncomputable def hexagonMap (c : GridCommutation G) (k : Type*) [CommRing k]
    (S : SignAssignment n) :
    (State n →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (State n →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ c.IsHexagon r),
      Finsupp.single r.tgt
        ((((S.sign r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ m ∈ {c.left, c.right}ᶜ, (MvPolynomial.X m : MvPolynomial (Fin n) k) ^
            (r.rect.chain (m, G.O m)).toNat)

end GridCommutation

end Published3
