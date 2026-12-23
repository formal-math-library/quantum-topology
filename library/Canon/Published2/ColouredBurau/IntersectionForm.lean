import Mathlib.Data.Matrix.Basic

/-!
# The intersection form of a punctured disc with coloured punctures

The braid group acts on the first homology of a punctured disc, relative to a point of the boundary,
with coefficients twisted by colours of the punctures.  This is the coloured Burau representation,
for pure braids the Gassner representation.  It preserves the intersection form of the disc.
-/

namespace Published2.ColouredBurau

/-- The **intersection form** of the disc with `m` punctures, with coefficients twisted by the
colours `c₁, …, cₘ`, in matrix form.  It is the sesquilinear form that the coloured Burau
representation preserves.

The homology of the disc relative to a base point on its boundary has as a basis the loops
`x₁, …, xₘ`, where `xᵢ` runs once round the `i`-th puncture counterclockwise, from a base point
below the row of punctures.  The entry at `(i, j)` counts the intersections of `xᵢ` with the copy of
`xⱼ` that has its base point on the right of that of `xᵢ`, each with its sign and with the colour of
the loop that goes along `xᵢ` up to the intersection and then back along `xⱼ`:

* for `i < j` the loops are disjoint, and the entry is `0`;
* for `i = j` it is `1 - cᵢ⁻¹`;
* for `i > j` it is `(1 - cᵢ) (1 - cⱼ⁻¹)`.

See more: standard textbooks -/
def intersectionForm {R : Type*} [CommRing R] {m : ℕ} (c : Fin m → Rˣ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if i < j then 0 else if i = j then 1 - ↑(c i)⁻¹ else (1 - ↑(c i)) * (1 - ↑(c j)⁻¹)

end Published2.ColouredBurau
