/-
The SO(3) Turaev–Viro invariant of a triangulated 3-manifold at an odd level.
-/
import Canon.TuraevViro.StateSum

/-!
# The SO(3) Turaev–Viro invariant at an odd level

For an odd level `r`, a triangulated 3-manifold `(M, T)` and a root of unity `A`, the `SO(3)`
Turaev–Viro invariant `TV'_r(M)` is the number given by the state sum over the admissible
colourings of the edges of `T` by the even colours `0, 2, …, r - 3`.  The definition writes the
state sum out in full; it is the state sum `TuraevViro.GluedTetrahedra.turaevViroSO3`.

## Main definitions

* `TuraevViro.GluedTetrahedra.invariantSO3`: the number `TV'_r(M)` computed on the triangulation
  `T`.
-/

namespace TuraevViro

namespace GluedTetrahedra

variable {K : Type*} [Field K]

/-- The `SO(3)` Turaev–Viro invariant `TV'_r(M)` of odd level `r` of a space `M` with a
triangulation `T` by glued tetrahedra, at the unit `A` of the field `K`:

`η'_r^(2|V|) ∑_{c ∈ A'_r} ∏_{e ∈ E} |e|_c ∏_{Δ} |Δ|_c / ∏_{f ∈ F} |f|_c`.

The sum is over the `SO(3)`-admissible colourings `c`, the maps from the edges of `T` to the even
colours `I'_r = {0, 2, …, r - 3}` whose six colours on every tetrahedron form an admissible
6-tuple; `V` is the set of the vertices of `T` that are not ideal (it is empty for an ideal
triangulation), `E`, `F` are the sets of edges and faces of `T` and `Δ` runs over its tetrahedra;
the weights are those of the invariant `TV_r` over all colours, taken at the same `A`:
`|e|_c = (-1)^(c e) [c e + 1]`, `|f|_c` is the trihedral coefficient of the colours of the three
edges of `f` and `|Δ|_c` the tetrahedral coefficient `|c₁₂ c₁₃ c₂₃; c₃₄ c₂₄ c₁₄|` of the colours
of the six edges of `Δ`; and `η'_r² = (A² - A⁻²)² / (-r)`.

See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: computed on the given triangulation, ordinary, ideal or partially ideal (that it depends on `M` only is a theorem); the root of unity `A` is an argument, the source having a primitive `2r`-th root; `η'_r` enters through its square; for even `r` and other `A` the formula is kept, `x/0 = 0`. -/
noncomputable def invariantSO3 {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ)
    (A : Kˣ) : K :=
  ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
    ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
      (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
          (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
            (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
            (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
        ∏ f : T.Face, theta A (T.sideColours c (T.side (f, false))).1
          (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2

end GluedTetrahedra

end TuraevViro
