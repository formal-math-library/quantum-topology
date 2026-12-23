import Canon.NormalSurface.Cone

/-!
# The rows of the matching equations

The matching equations of normal surface theory are linear. Each is given by its row of integer
coefficients, one for every disc type of every tetrahedron.

## Main definitions

* `Published3.arcRow K s F u`: the coefficients of the number of arcs that cut off a corner.
* `Published3.matchingRows K`: the rows of the matching equations of a triangulation.
-/

namespace Published3

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The **arc row** of the tetrahedron `s` at the corner `u` of the triangle `F`: the coefficients
of the linear form that counts the normal arcs of `F` around `u` on the discs in `s`. The
coefficient of a disc type is the number of these arcs on one disc of that type.

See more: hass-lagarias-pippenger-complexity p.11
See more: hass-lagarias-pippenger-complexity p.12
Convention: the source's case is that of a triangular face `F` of `s` and a corner `u` of `F`; for all other `F` and `u` the coefficient of a disc type of `s` is `1` if it separates `u` from the rest of `F`, where vertices outside `s` count as lying off the marked side, and `0` if not. -/
def arcRow (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ :=
  fun p => _root_.NormalSurface.arcCount K (Pi.single p 1) s F u

/-- The **matching rows** of the triangulation `K`: for each corner of each triangle `F`, the row of
the equation that two tetrahedra with the face `F` have equally many arcs around that corner.

See more: hass-lagarias-pippenger-complexity p.15
Convention: the two sides of an equation are subtracted, so that every equation gives two rows with opposite signs; a tetrahedron compared with itself gives the row zero. -/
def matchingRows : Set ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ) :=
  {r | ∃ s t F u, F.card = 3 ∧ F ⊆ s.1 ∧ F ⊆ t.1 ∧ u ∈ F ∧ r = arcRow K s F u - arcRow K t F u}

end Published3
