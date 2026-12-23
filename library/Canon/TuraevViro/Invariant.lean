/-
The Turaev–Viro invariant of a triangulated 3-manifold at a level.
-/
import Canon.TuraevViro.StateSum

/-!
# The Turaev–Viro invariant at a level

For a level `r`, a triangulated 3-manifold `(M, T)` and a root of unity `A`, the Turaev–Viro
invariant `TV_r(M)` is the number given by the state sum over the admissible colourings of the
edges of `T` by the colours `0, …, r - 2`.  The definition writes the state sum out in full; it
is the state sum `TuraevViro.GluedTetrahedra.turaevViro` of Kauffman and Lins.

## Main definitions

* `TuraevViro.GluedTetrahedra.invariant`: the number `TV_r(M)` computed on the triangulation `T`.
-/

namespace TuraevViro

namespace GluedTetrahedra

variable {K : Type*} [Field K]

/-- The Turaev–Viro invariant `TV_r(M)` of level `r` of a space `M` with a triangulation `T` by
glued tetrahedra, at the unit `A` of the field `K`:

`η_r^(2|V|) ∑_{c ∈ A_r} ∏_{e ∈ E} |e|_c ∏_{Δ} |Δ|_c / ∏_{f ∈ F} |f|_c`.

The sum is over the admissible colourings `c` of the edges of `T` by `0, …, r - 2`, those whose
six colours on every tetrahedron form an admissible 6-tuple; `V` is the set of the vertices of
`T` that are not ideal, `E`, `F` are the sets of edges and faces of `T` and `Δ` runs over its
tetrahedra; `|e|_c = (-1)^(c e) [c e + 1]` is the weight of the colour of `e`, `|f|_c` is the
trihedral coefficient of the colours of the three edges of `f`, and `|Δ|_c` is the tetrahedral
coefficient `|c₁₂ c₁₃ c₂₃; c₃₄ c₂₄ c₁₄|` of the colours of the six edges of `Δ`; and
`η_r² = (A² - A⁻²)² / (-2r)`.

See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: computed on the given triangulation, ordinary, ideal or partially ideal (that it depends on `M` only is a theorem); the root of unity `A` is an argument, the source having a primitive `4r`-th root, or `2r`-th for odd `r`; `η_r` enters through its square; for other `A` the formula is kept, `x/0 = 0`. -/
noncomputable def invariant {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ)
    (A : Kˣ) : K :=
  ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
    ∑ c ∈ T.admissibleColourings r,
      (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
          (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
            (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
            (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
        ∏ f : T.Face, theta A (T.sideColours c (T.side (f, false))).1
          (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2

end GluedTetrahedra

end TuraevViro
