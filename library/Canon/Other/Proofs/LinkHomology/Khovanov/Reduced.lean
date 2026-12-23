import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# Reduced Khovanov homology

A point is marked on the diagram.  The reduced complex keeps at each vertex of the cube the
quotient of `V` by `v₋` on the marked circle.
-/

namespace Canon.LinkHomology

/-- A marked point on a diagram: on the edge at a slot, or on a free circle.

-/
abbrev MarkedPoint (D : UnorientedDiagram) : Type :=
  (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles

/-- The circle that carries the marked point in a state. -/
def markedCircle {D : UnorientedDiagram} (p : MarkedPoint D)
    (B : Finset (Fin D.numCrossings)) : D.Circle B :=
  Sum.elim (D.circleThrough B) Sum.inr p

variable (R : Type*) [CommRing R] (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram)

/-- The differential of the reduced complex: the Khovanov differential followed by dropping
every generator whose marked circle is labelled `x`.


-/
def reducedDifferential :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R) :=
  LinearMap.pi fun g =>
    if g.label (markedCircle p g.state) = .one then
      (LinearMap.proj g).comp (khovanovDifferential R D)
    else 0

/-- The reduced chain group of bidegree `(i, j)`: generators of homological degree `i` whose
marked circle is labelled `1` and whose quantum degree is `j + 1`. They form a basis of the
quotient of the Khovanov complex by the marked label `x`.


-/
def reducedKhovanovChains (i j : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  supportedChains R D.toUnorientedDiagram fun g =>
    g.homologicalDegree = i ∧ g.quantumDegree = j + 1 ∧ g.label (markedCircle p g.state) = .one

/-- The reduced cocycles of bidegree `(i, j)`: the kernel of the reduced differential.

-/
def reducedKhovanovCycles (i j : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  reducedKhovanovChains R D p i j ⊓ LinearMap.ker (reducedDifferential R D p)

/-- The reduced Khovanov homology of a diagram with a marked point: the homology of the complex
obtained by putting `V/⟨v₋⟩` on the marked circle at every vertex of the cube.



-/
abbrev reducedKhovanovHomology (i j : ℤ) : Type _ :=
  reducedKhovanovCycles R D p i j ⧸
    ((reducedKhovanovChains R D p (i - 1) j).map (reducedDifferential R D p)).comap
      (reducedKhovanovCycles R D p i j).subtype

end Canon.LinkHomology
