/-
The Turaev–Viro state sums of a triangulation by glued tetrahedra.
-/
import Canon.TuraevViro.Colouring
import Canon.TuraevViro.Coefficient
import Mathlib.Data.Fintype.BigOperators

/-!
# Turaev–Viro state sums

For a triangulation `T` by glued tetrahedra, a level `r` and a unit `A` of a field `K`, this file
defines the Turaev–Viro state sums `T.turaevViro r A` and `T.turaevViroSO3 r A` in the form of
Kauffman and Lins, with trihedral and tetrahedral coefficients, together with the weights of faces
and tetrahedra with which the same sums are written in terms of quantum `6j`-symbols.

The state sums are functions of the triangulation.  That they depend only on the underlying
manifold, when `A` is a suitable root of unity, is a theorem and is not used here.

## Main definitions

* `TuraevViro.GluedTetrahedra.faceWeight`, `TuraevViro.GluedTetrahedra.tetWeight`: the weights
  `|f|_c` and `|Δ|_c` of the `6j`-symbol form.
* `TuraevViro.GluedTetrahedra.turaevViro`, `TuraevViro.GluedTetrahedra.turaevViroSO3`: the state
  sums `TV_r` and `TV'_r`.
-/

namespace TuraevViro

namespace GluedTetrahedra

open QuantumGroup

variable {K : Type*} [Field K]

/-- The weight `|f|_c` of a face `f` in the `6j`-symbol form of the state sum: the face symbol
`|c(e₁), c(e₂), c(e₃)|` of the colours of the three edges of `f`.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the edges are those of the first side of the face (the second has the same three; the symbol is symmetric). Outside the source's domain (a colouring that is not admissible, a unit `A` other than its roots of unity) the same formula is kept: truncated subtraction, halves rounded down, `x / 0 = 0`. -/
def faceWeight {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (f : T.Face) : K :=
  faceSymbol A (T.sideColours c (T.side (f, false))).1 (T.sideColours c (T.side (f, false))).2.1
    (T.sideColours c (T.side (f, false))).2.2

/-- The weight `|Δ|_c` of a tetrahedron `t` in the `6j`-symbol form of the state sum: the quantum
`6j`-symbol of the colours `c(e₁₂), c(e₁₃), c(e₂₃), c(e₃₄), c(e₂₄), c(e₁₄)` of its six edges, where
`e_{ab}` joins the `a`-th and the `b`-th vertex of `t`.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the vertices `1, 2, 3, 4` of a tetrahedron in the source are `0, 1, 2, 3` here. Outside the source's domain (a colouring that is not admissible, a unit `A` other than its roots of unity) the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
def tetWeight {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (t : T.Tet) : K :=
  sixJ A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
    (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide))
    (T.colour c t 0 3 (by decide))

/-- The weight of a colouring `c` in the state sum of Kauffman and Lins: the product over the edges
of `(-1)^(c e) [c e + 1]`, times the product over the tetrahedra of the tetrahedral coefficients of
the colours of their six edges, divided by the product over the faces of the trihedral coefficients
of the colours of their three edges. -/
noncomputable def kauffmanLinsWeight {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (A : Kˣ) (c : T.Edge → ℕ) : K :=
  (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
      (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
        (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
        (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
    ∏ f : T.Face, theta A (T.sideColours c (T.side (f, false))).1
      (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2

/-- The `r`-th Turaev–Viro state sum of a triangulation `T` at `A`, in the form of Kauffman and
Lins: `η_r^(2|V|)` times the sum over the admissible colourings `c` of
`∏_e |e|_c ∏_Δ |Δ|_c / ∏_f |f|_c`, where `|e|_c = (-1)^(c e) [c e + 1]`, `|f|_c` is the trihedral
coefficient of the colours of the edges of `f`, `|Δ|_c` the tetrahedral coefficient of the colours
of the edges of `Δ`, `V` is the set of vertices that are not ideal and
`η_r² = (A² - A⁻²)² / (-2r)`.

The source takes `A` to be a primitive `4r`-th root of unity, or a primitive `2r`-th root of unity
for odd `r`, with `r ≥ 3`; then `[1], …, [r - 1]` do not vanish and no division by zero occurs.
It is a function of the triangulation; its invariance under change of triangulation is a theorem.

See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: `η_r` enters only through its square `(A² - A⁻²)² / (-2r)`, so no root is chosen. Outside the source's domain (`r < 3`, or `A` not one of its roots of unity) the default is the same formula with `x / 0 = 0`: so it is `0` for `r ≤ 1` if `T` has an edge, and at `r = 2` only the colouring `0` counts. -/
noncomputable def turaevViro {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ)
    (A : Kˣ) : K :=
  ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
    ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c

/-- The `r`-th `SO(3)` Turaev–Viro state sum of a triangulation `T` at `A`, for odd `r`: the sum
of the same weights as in `turaevViro`, over the admissible colourings with even values only, with
`η'_r² = (A² - A⁻²)² / (-r)` in place of `η_r²`.

See more: detcherry-kalfagianni-yang-tv-volume p.10
Convention: `η'_r` enters only through its square `(A² - A⁻²)² / (-r)`, so no root is chosen. Outside the source's domain (`r` even, `r < 3`, or other units `A`) the default is the same formula with `x / 0 = 0`: so it is `0` for `r ≤ 1` if `T` has an edge, and at `r = 2` only the colouring `0` counts. -/
noncomputable def turaevViroSO3 {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ)
    (A : Kˣ) : K :=
  ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
    ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e), T.kauffmanLinsWeight A c

end GluedTetrahedra

end TuraevViro
