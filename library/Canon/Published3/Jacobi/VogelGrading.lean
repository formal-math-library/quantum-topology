/-
The grading of the spaces of connected Jacobi diagrams and of Vogel's algebra.
-/
import Canon.Jacobi.VogelRing

/-!
# The degree of connected Jacobi diagrams and the grading of Vogel's algebra

The degree of a uni-trivalent graph is half the number of its vertices, univalent and trivalent.
The relations AS and IHX keep the number of trivalent vertices and the legs, so the degree grades
the span of the connected diagrams with given legs.  Vogel's algebra `Λ` lies in such a span for
three legs; its product inserts one diagram at a trivalent vertex of another, and the degree,
counted from the degree of the unit, is additive.

## Main definitions

* `Published3.Jacobi.connDegreePart R L n`: the connected diagrams with legs `L` of degree `n`.
* `Published3.Jacobi.lambdaDegreePart d`: the part of degree `d` of Vogel's algebra.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi

/-- The part of degree `n` of the connected part `A(L; R)conn` of the space of Jacobi diagrams with
legs `L` modulo AS and IHX: the submodule spanned by the classes of the connected diagrams of
degree `n`, that is, with `2 n` vertices in all, the legs and the trivalent vertices.  For the legs
`L = Fin k` it is the space of fixed diagrams of degree `n` with `k` legs, and for no leg, `L =
Empty`, it is the span `A(∅; R)conn` of the connected trivalent graphs in degree `n`.

See more: cdm-vassiliev-book p.222
See more: ohtsuki-problems-invariants p.146
Convention: over any commutative ring, where the sources take the rational numbers, and as a submodule of the space of all diagrams with legs `L`; with `L` infinite there is no diagram. -/
def connDegreePart (R : Type*) [CommRing R] (L : Type*) [DecidableEq L] (n : ℕ) :
    Submodule R (Space R L) :=
  Submodule.span R {x | ∃ (m : ℕ) (D : Diagram (Fin m) L),
    D.Connected ∧ m + Nat.card L = 2 * n ∧ x = Space.of R m D}

/-- The part of degree `d` of Vogel's graded algebra `Λ`: the elements of `Λ` that are combinations
of connected diagrams with three legs and `2 d + 1` trivalent vertices.  These diagrams have degree
`d + 2` in the space of fixed diagrams with three legs, half the number of all their vertices; the
shift by two gives the unit, the class of the tripod, the degree zero, so that the degree is
additive under the product.

See more: lieberum-vassiliev-not-from-semisimple p.6
See more: cdm-vassiliev-book p.222
Convention: the degree is that of the algebra: the unit has degree 0, `t` has degree 1 and `x_k` has degree `k`. -/
def lambdaDegreePart (d : ℕ) : Submodule ℚ Lambda :=
  (connDegreePart ℚ (Fin 3) (d + 2)).comap Lambda.val

end Published3.Jacobi

end
