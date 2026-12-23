/-
String links as unoriented tangles in a box of unit width, after Chmutov–Duzhin–Mostovoy,
Introduction to Vassiliev knot invariants, §1.7.3.

Main declaration: `TangleB.IsStringLinkSet`.
-/
import Canon.Tangle.Basic

open Set

namespace TangleB

/-- `IsStringLinkSet w₀ w₁ h₀ h₁ x K` says that the subset `K` of `ℝ³` is a string link on `n`
strings in the box `B = [w₀, w₁] × [-1, 1] × [h₀, h₁]` of unit width, over the points
`pᵢ = (x i, 0, h₁)` of the upper face of `B`.

That is: `K` is an unoriented tangle in `B`, the image of a parametrised tangle whose box,
moved by the translation by `(w₀, 0, h₀)`, is `B`; the tangle is made of `n` intervals and has
no closed component; and the end points of its `i`-th interval are `pᵢ` and the point
`qᵢ = (x i, 0, h₀)` of the lower face vertically below `pᵢ`, in either order. The points `pᵢ`
are then pairwise different and lie on the open upper edge of `B` in the plane `y = 0`.

See more: cdm-vassiliev-book p.29
Convention: the points `pᵢ` on the upper face in the plane `y = 0` are given by their first coordinates `x i`; a tangle in `B` is a parametrised tangle of `TangleB`, whose box has a corner at the origin, moved by the translation by `(w₀, 0, h₀)`; no set is a string link unless `w₁ - w₀ = 1`.
-/
def IsStringLinkSet {n : ℕ} (w₀ w₁ h₀ h₁ : ℝ) (x : Fin n → ℝ) (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  w₁ - w₀ = 1 ∧ ∃ T : TangleB n 0, T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
    K = (fun q => q + (w₀, 0, h₀)) '' T.carrier ∧
    ∀ i : Fin n, ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) =
      {(x i, 0, h₁), (x i, 0, h₀)}

end TangleB
