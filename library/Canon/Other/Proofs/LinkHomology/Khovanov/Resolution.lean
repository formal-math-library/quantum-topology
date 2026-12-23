import Canon.Other.Proofs.LinkHomology.Khovanov.Reduced

/-!
# Partial resolutions of a diagram inside its Khovanov bracket

Resolving some of the crossings of a diagram in a given way cuts a part out of the flattened cube.
With the shifts of height and degree that it inherits, this part is the bracket of the partially
resolved diagram. The proofs of invariance under the Reidemeister moves compare such parts with
each other and with the bracket of the simpler diagram.
-/

namespace Canon.LinkHomology

variable (R : Type*) [CommRing R] (D : UnorientedDiagram)

/-- The chain group of bidegree `(h, q)` of the Khovanov bracket: the span of the generators of
height `h` and degree `q`, height being the number of `1`-smoothings and degree the sum of the
degrees of the labels plus the height.


-/
def bracketChains (p : ℤ × ℤ) : Submodule R (KhovanovGenerator D → R) :=
  supportedChains R D fun g => g.bracketHeight = p.1 ∧ g.bracketDegree = p.2

/-- The part of the bracket in which the crossings of `S` are resolved as `E` says: those in `E`
by the `1`-smoothing and the others in `S` by the `0`-smoothing.


-/
def resolutionPart (S E : Finset (Fin D.numCrossings)) : Submodule R (KhovanovGenerator D → R) :=
  supportedChains R D fun g => g.state ∩ S = E

/-- The projection of a chain to the generators with the property `P`. -/
def supportProjection (P : KhovanovGenerator D → Prop) [DecidablePred P] :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  LinearMap.pi fun g => if P g then LinearMap.proj g else 0

/-- The component of the Khovanov differential of the bracket that leads from the part of one
resolution `E` of the crossings in `S` to the part of another resolution `F` of them.


-/
def differentialComponent (S E F : Finset (Fin D.numCrossings)) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  supportProjection R D (fun g => g.state ∩ S = F) ∘ₗ bracketDifferential R D 0 0 ∘ₗ
    supportProjection R D (fun g => g.state ∩ S = E)

/-- Tensoring with the basis element `ℓ` on an additional circle. Where the resolution `F` of the
crossings in `S` is the resolution `E` with one more circle, the one through the point `p`, a
generator of the part of `E` goes to the generator of the part of `F` that has the label `ℓ` on
that circle, the same smoothings outside `S`, and at every point off that circle the label that
the given generator has there.


-/
def adjoinCircle (S E F : Finset (Fin D.numCrossings)) (p : MarkedPoint D) (ℓ : KhovanovLabel) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    if g.state ∩ S = E ∧ g'.state ∩ S = F ∧ g'.state \ S = g.state \ S ∧
        g'.label (markedCircle p g'.state) = ℓ ∧
        ∀ q, markedCircle q g'.state ≠ markedCircle p g'.state →
          g'.label (markedCircle q g'.state) = g.label (markedCircle q g.state)
    then 1 else 0)

/-- The image in `D'` of a point of `D`: slots follow the map of crossings, free circles the given
points. -/
def mapPoint {D D' : UnorientedDiagram} (e : Fin D.numCrossings → Fin D'.numCrossings)
    (f : Fin D.numFreeCircles → MarkedPoint D') : MarkedPoint D → MarkedPoint D' :=
  Sum.elim (fun x => .inl (e x.1, x.2)) f

/-- The relabelling of the generators of one part along a map `e` of crossings and a map `φ` of
points. A generator of the part of `E` in the bracket of `D` goes to the one of the part of `F` in
the bracket of `D'` whose state outside `S'` is the image under `e` of the state outside `S` and
whose label at the image under `φ` of each point is the label at that point. Where resolving the
crossings in `S` as `E` says turns `D` into the same diagram as resolving those in `S'` as `F`
says turns `D'` into, this identifies the two parts.


-/
def transferChains {D D' : UnorientedDiagram} (S E : Finset (Fin D.numCrossings))
    (S' F : Finset (Fin D'.numCrossings)) (e : Fin D.numCrossings → Fin D'.numCrossings)
    (φ : MarkedPoint D → MarkedPoint D') :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    if g.state ∩ S = E ∧ g'.state ∩ S' = F ∧ g'.state \ S' = (g.state \ S).image e ∧
        ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state)
    then 1 else 0)

end Canon.LinkHomology
