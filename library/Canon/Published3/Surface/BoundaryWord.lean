/-
The boundary circles of a compact surface as words in the free generators of its group.
-/
import Canon.Published3.Seifert.Orbifold

/-!
# The boundary words of a compact surface

The fundamental group of a compact connected surface with `m + 1` boundary circles is free.  It has
free generators `a_1, …, a_m`, which run round all boundary circles but one, together with two loops
`u_j`, `v_j` for every handle of an orientable surface, or the core `v_j` of every crosscap of a
surface that is not orientable.  These are the generators `Published3.Seifert.Generator` of the
closed surface with `m` punctures.

## Main definitions

* `Published3.boundaryWord orientable g m j`: the word of the `j`-th boundary circle.
-/

namespace Published3

/-- The **boundary words** of the compact connected surface with the given orientability, the genus
`g` (the number of crosscaps, if it is not orientable) and `m + 1` boundary circles: elements of the
free group of the surface that represent its boundary circles, up to conjugation and inversion. The
first `m` of them are the generators `a_1, …, a_m`, and the last one is
`a_1 ⋯ a_m [u_1, v_1] ⋯ [u_g, v_g]` for an orientable surface and `a_1 ⋯ a_m v_1² ⋯ v_g²` for one
that is not.

See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358)
Convention: the last boundary circle is the one without a generator of its own, and its word begins with the generators of the other circles. -/
def boundaryWord (orientable : Bool) (g m : ℕ) :
    Fin (m + 1) → FreeGroup (Seifert.Generator g m orientable) :=
  Fin.snoc (fun i => FreeGroup.of (.a i)) (Seifert.orbifoldWord g m orientable)

end Published3
