import Canon.Grid.HatTau

/-!
# The differential of the hat grid complex

The hat grid complex of a grid diagram of a knot is the quotient of its grid complex by one of the
variables.  Over the field with two elements the grid states are a basis of it over the polynomial
ring in the other variables.

## Main definition

* `Published3.Grid.hatDifferential G i`: its differential.
-/

namespace Published3.Grid

/-- The **differential of the hat grid complex** `Ĉ(G) = C⁻(G) / U_i C⁻(G)` of a grid diagram `G` of
a knot over the field with two elements, where `U_i` is the variable of the `O` of the column `i`.
The grid states are a basis of `Ĉ(G)` over the polynomial ring in the other variables.  The
differential sends a grid state `x` to the sum, over all empty rectangles `r` that start at `x` and
do not contain the `O` of the column `i`, of the state at which `r` ends times the product of the
variables of the `O`s in `r`.

See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: the source takes the first variable, here it is that of any column `i`; `Ĉ(G)` is a module over the polynomial ring in all variables, on which `U_i` acts as `0`; rectangles that contain an `X` are counted; for a diagram of a link with several components this is the quotient by one variable alone, not by one for each component. -/
noncomputable def hatDifferential {n : ℕ} (G : Grid.Diagram n) (i : Fin n) :
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
        Grid.Diagram.IsHatTau.varMultiples n i) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
        Grid.Diagram.IsHatTau.varMultiples n i) :=
  Grid.Diagram.IsHatTau.differential G i

end Published3.Grid
