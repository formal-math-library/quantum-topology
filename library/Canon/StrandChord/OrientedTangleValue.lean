/-
The element of an elementary tangle diagram with any orientation, by reversing components.
-/
import Canon.StrandChord.ElementaryTangleValue

/-!
# `Z(T)` for an elementary tangle diagram with any orientation

Le, Murakami and Ohtsuki define `Z(T)` first for the elementary tangle diagrams `X⁺_{k,n}`,
`X⁻_{k,n}`, `U_{k,n}`, `V_{k,n}` with the orientation of their Figure 2, and then for the same
diagrams with any orientation by one rule: when `T` is obtained from `T'` by reversing one
component `C`, then `Z(T) = S_C(Z(T'))`, where `S_C` is the orientation-reversal map of `C`.
A diagram `T` with any orientation is reached from the diagram `T₀` of Figure 2 by reversing
its reversed components `C_1, …, C_r` one after another, so that
`Z(T) = S_{C_r}(⋯ S_{C_1}(Z(T₀)) ⋯)`.

## Main definitions

* `StrandChord.ElementaryTangle.orientedValue T`: the element `Z(T)` got in this way.
-/

namespace StrandChord

namespace ElementaryTangle

variable {m : ℕ}

/-- The element **`Z(T)`** of an elementary tangle diagram `T` with any orientation of its
components, in the completed algebra of chord diagrams on the components of `T` over `ℂ`.  Let
`T₀` be the same diagram with the orientation of Figure 2, no component reversed, for which
`Z(T₀)` is `StrandChord.ElementaryTangle.value T₀`, and let `C_1, …, C_r` be the reversed
components of `T`.  Then `T` is obtained from `T₀` by reversing `C_1, …, C_r` one after
another, and the rule `Z(T) = S_C(Z(T'))`, for `T` obtained from `T'` by reversing the one
component `C`, used once for each of them, gives

`Z(T) = S_{C_r}(⋯ S_{C_2}(S_{C_1}(Z(T₀))) ⋯)`.

Here `S_C` is the orientation-reversal map of the component `C`: it sends a chord diagram to the
diagram with the end points on `C` in the opposite order, times `-1` to the number of these end
points.

See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.8
Convention: components are numbered and read as for `StrandChord.ElementaryTangle.value`: from `0`, left to right, each of them a strand read against its arrow. The reversed components are taken in the order of their numbers, `C_1 < ⋯ < C_r`; any other order gives the same element: the maps `S_C` commute. -/
noncomputable def orientedValue :
    (T : ElementaryTangle m) → CompletedChordAlgebra ℂ (Fin T.components)
  | pos k rev => rev.sort.foldl (fun z c => reverseStrand (m + 1) c z) (value (pos k ∅))
  | neg k rev => rev.sort.foldl (fun z c => reverseStrand (m + 1) c z) (value (neg k ∅))
  | cup k rev => rev.sort.foldl (fun z c => reverseStrand m c z) (value (cup k ∅))
  | cap k rev => rev.sort.foldl (fun z c => reverseStrand m c z) (value (cap k ∅))

end ElementaryTangle

end StrandChord
