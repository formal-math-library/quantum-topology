/-
The complexity `χ₋` of a compact orientable surface.
-/
import Canon.Surface.Basic

/-!
# The complexity `χ₋` of a compact orientable surface

For a compact surface `S` with connected components `S₁, …, S_k` one puts
`χ₋(S) = ∑ max (-χ(Sᵢ)) 0`, where `χ` is the Euler characteristic.  Spheres, discs, annuli and
tori contribute nothing; every other orientable component contributes `-χ(Sᵢ) > 0`.  This number
is what the Thurston norm of a 3-manifold minimises.

A compact connected orientable surface of genus `g` with `n` boundary circles has Euler
characteristic `2 - 2 g - n`, so its contribution is `2 g + n - 2`, cut off at zero.  The file
uses this closed formula on the types `(g, n)` of `Surface.IsOfType`.

## Main definitions

* `Surface.chiMinusOfType g n`: the number `max (2 g + n - 2) 0`.
* `Surface.HasChiMinus S c`: the space `S` is a compact orientable surface, possibly empty or
  disconnected, and `c` is its complexity `χ₋(S)`.
-/

namespace Surface

/-- The contribution `max (-χ) 0` to the complexity `χ₋` of a compact connected orientable
surface of genus `g` with `n` boundary circles.  Its Euler characteristic is `χ = 2 - 2 g - n`,
so the contribution is `2 g + n - 2` when that is positive and `0` otherwise; subtraction of
natural numbers stops at zero, which is the cut-off. -/
def chiMinusOfType (g n : ℕ) : ℕ :=
  2 * g + n - 2

/-- The number `c` is the complexity `χ₋(S)` of the compact orientable surface `S`.

The space `S` is cut into finitely many open pieces `C₀, …, C_{k-1}` that are pairwise disjoint
and cover it, the piece `C j` being a compact connected orientable surface of genus `g j` with
`n j` boundary circles and no punctures, and `c` is the sum of the contributions
`max (2 (g j) + n j - 2) 0` of the pieces.  The pieces are then the connected components of `S`.
The empty surface is allowed (`k = 0`) and has complexity `0`.  A space that is not a finite
union of such pieces has no complexity.

See more: friedl-vidussi-twisted-alexander-fibered p.1
See more: lackenby-algorithms-3-manifold-theory p.31
Convention: only orientable surfaces are covered, and `-χ` of a component of genus `g` with `n` boundary circles is computed as `2 g + n - 2`. -/
def HasChiMinus (S : Type*) [TopologicalSpace S] (c : ℕ) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set S) (g n : Fin k → ℕ),
    (∀ j, IsOpen (C j)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = Set.univ ∧
      (∀ j, IsOfType (C j) (g j) (n j) 0) ∧ c = ∑ j, chiMinusOfType (g j) (n j)

end Surface
