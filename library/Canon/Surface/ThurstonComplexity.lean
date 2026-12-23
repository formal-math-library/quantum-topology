/-
The Thurston complexity of a compact orientable surface, as a natural number.
-/
import Canon.Surface.ChiMinus

/-!
# The Thurston complexity `χ₋(S)` as a number

For a compact orientable surface `S` with connected components `S₁, …, S_k` the Thurston
complexity is `χ₋(S) = ∑ max (-χ(Sᵢ)) 0`, with `χ` the Euler characteristic.  The relation
`Surface.HasChiMinus S c` says that `S` is such a surface and that `c` is this sum.  A surface
has only one complexity, so the relation is the graph of a function on compact orientable
surfaces; this file names that function.

## Main definition

* `Surface.chiMinus S`: the Thurston complexity of `S`, a natural number.
-/

namespace Surface

/-- The **Thurston complexity** `χ₋(S)` of a compact orientable surface `S`, which may be
disconnected or empty: the sum over the connected components `Sᵢ` of `S` of the numbers
`max (-χ(Sᵢ)) 0`, where `χ` is the Euler characteristic.  Spheres, discs, annuli and tori
contribute `0`; a component of genus `g` with `n` boundary circles has `χ = 2 - 2 g - n` and
contributes `2 g + n - 2` when that is positive.

The value is the natural number `c` for which `Surface.HasChiMinus S c` holds, written as the
least such number; a space has at most one.

See more: friedl-vidussi-twisted-alexander-fibered p.1
See more: lackenby-certification-knottedness p.2
Convention: a space that is not a finite union of compact connected orientable surfaces (with or without boundary) has no complexity and gets the value `0`. -/
noncomputable def chiMinus (S : Type*) [TopologicalSpace S] : ℕ :=
  sInf {c : ℕ | HasChiMinus S c}

end Surface
