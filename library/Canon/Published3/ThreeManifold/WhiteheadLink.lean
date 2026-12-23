/-
The ideal triangulation of the complement of the Whitehead link by four tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# The complement of the Whitehead link

## Main definitions

* `Published3.whiteheadLink`: the ideal triangulation of the complement of the Whitehead link by
  four tetrahedra, the quarters of an octahedron.
-/

open Equiv TuraevViro

namespace Published3

/-- The gluing maps: those between neighbouring quarters, and those of the outer faces. -/
def whiteheadPerm : Fin 4 ⊕ Fin 4 → Perm (Fin 4) :=
  Sum.elim (fun _ => swap 2 3) ![swap 2 3, swap 0 1, swap 2 3, swap 0 1]

/-- The sides of the faces, each named by the vertex opposite to it: the quarter `t` meets the
quarter `t + 1`, and the eight outer sides, the faces of the octahedron, are glued in four pairs. -/
def whiteheadSide : (Fin 4 ⊕ Fin 4) × Bool ≃ Fin 4 × Fin 4 where
  toFun x := x.1.elim (fun t => if x.2 then (t + 1, 3) else (t, 2)) fun k =>
    if x.2 then ![(3, 1), (1, 0), (0, 0), (0, 1)] k else ![(1, 1), (2, 1), (2, 0), (3, 0)] k
  invFun y := ![![(.inr 2, true), (.inr 1, true), (.inr 2, false), (.inr 3, false)] y.1,
    ![(.inr 3, true), (.inr 0, false), (.inr 1, false), (.inr 0, true)] y.1,
    (.inl y.1, false), (.inl (y.1 - 1), true)] y.2
  left_inv := by decide
  right_inv := by decide

/-- The complement of the **Whitehead link**, triangulated by four ideal tetrahedra. It is an ideal
octahedron with the faces identified in pairs, cut into quarters along the diagonal that joins two
opposite vertices `n` and `s`: with the other four vertices `v₀, v₁, v₂, v₃` in cyclic order, the
quarter `t` has the vertices `n, s, v_t, v_{t+1}`, numbered `0, 1, 2, 3`. The faces of the
octahedron are glued by `n v₁ v₂ ↔ n v₀ v₃`, `n v₂ v₃ ↔ s v₁ v₂`, `s v₂ v₃ ↔ s v₁ v₀` and
`s v₃ v₀ ↔ n v₀ v₁`.

See more: purcell-hyperbolic-knot-theory p.142; ghrs-1-efficient-triangulations p.23
Convention: the manifold is compact, the tetrahedra being cut off at their vertices, with two tori as boundary. -/
abbrev whiteheadLink : GluedTetrahedra (GluedSpace whiteheadSide whiteheadPerm fun _ _ => True) where
  Tet := Fin 4
  Face := Fin 4 ⊕ Fin 4
  side := whiteheadSide
  perm := whiteheadPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end Published3
