/-
The peripheral loops of a punctured surface in a free basis of its group.
-/
import Canon.Published2.PuncturedSurfaceGroup
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Peripheral loops in a free basis

In the standard presentation of the group of a surface with `n + 1` punctures the relation expresses
the loop round the last puncture by the other generators.  So these form a free basis of the group.

## Main definition

* `Published2.PuncturedSurfaceGroup.peripheral g n j`: the loop round the puncture `j` as a word in
  this basis.
-/

namespace Published2.PuncturedSurfaceGroup

/-- The **peripheral loops** of the oriented surface of genus `g` with `n + 1` punctures, as words
in the free basis `aᵢ`, `bᵢ`, `p_j` of its fundamental group, with `i < g` and `j < n`.  The loop
round the puncture `j < n` is `p_j`, and the loop round the last puncture is the inverse of
`[a₁, b₁] ⋯ [a_g, b_g] · p₁ ⋯ p_n`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Mondello, Topology of representation spaces of surface groups in PSL_2(R) with
assigned boundary monodromy and nonzero Euler number, arXiv:1607.04634, Section 1.5; Frohman,
Kania-Bartoszynska, Lê, Unicity for representations of the Kauffman bracket skein algebra,
arXiv:1707.09234; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II)
Convention: the basis consists of the standard generators of the surface with the last puncture filled in. -/
def peripheral (g n : ℕ) : Fin (n + 1) → FreeGroup (Generator g n) :=
  Fin.snoc (fun j => FreeGroup.of (.p j)) (relator FreeGroup.of)⁻¹

end Published2.PuncturedSurfaceGroup
