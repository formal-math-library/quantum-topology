/-
Cubical chains of the integer lattice and their boundary operator.
-/
import Canon.Published3.Topology.ElementaryCube
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Cubical chains

A cubical chain is a formal combination of elementary cubes with integer coefficients. The boundary
of a cube is the sum of its faces with alternating signs.

## Main definitions

* `Published3.ElementaryCube.boundary`: the boundary operator of cubical chains.
* `Published3.ElementaryCube.orientedEdge a b`: the lattice edge from `a` to `b`, as a chain.
-/

namespace Published3.ElementaryCube

variable {d : ℕ}

/-- The face of the cube `Q` on which the coordinate `i`, in which the cube has length one, is
constant: the lower face for `t = 0` and the upper face for `t = 1`. -/
def face (Q : ElementaryCube d) (i : Fin d) (t : ℤ) : ElementaryCube d :=
  ⟨Q.corner + Pi.single i t, Q.directions.erase i⟩

/-- The **boundary operator** of the cubical chains of `ℝᵈ`, the formal combinations of elementary
cubes with integer coefficients. If the cube `Q` has length one in the coordinates `i₀ < i₁ < ⋯`,
its boundary is the sum over `j` of `(-1)ʲ` times the difference of the upper and the lower face in
the direction `i_j`. So the boundary of a unit square is the sum of its four edges, oriented one
after the other.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Hiraoka, Tsunoda, Limit theorems for random cubical homology, arXiv:1612.08485, Proposition
2.1; Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368, III.B -/
noncomputable def boundary : (ElementaryCube d →₀ ℤ) →ₗ[ℤ] (ElementaryCube d →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun Q => ∑ i ∈ Q.directions,
    (-1 : ℤ) ^ (Q.directions.filter (· < i)).card •
      (Finsupp.single (Q.face i 1) 1 - Finsupp.single (Q.face i 0) 1)

open Classical in
/-- The **oriented edge** from the lattice point `a` to the lattice point `b`, as a cubical chain:
if `b` is the next point after `a` in some direction, it is the elementary cube with these ends; if
`a` is the next point after `b`, it is the negative of that cube.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368, §III.B
Convention: it is zero when no edge joins the two points. -/
noncomputable def orientedEdge (a b : Fin d → ℤ) : ElementaryCube d →₀ ℤ :=
  ∑ i, ((if b = a + Pi.single i 1 then Finsupp.single ⟨a, {i}⟩ 1 else 0) -
    if a = b + Pi.single i 1 then Finsupp.single ⟨b, {i}⟩ 1 else 0)

end Published3.ElementaryCube
