import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# The first Reidemeister move in the Khovanov bracket

A curl whose `0`-resolution cuts off a small circle is put on a diagram, and the new crossing is
numbered after all the others. The bracket of the new diagram then splits by the smoothing of the
new crossing: the part with the `0`-smoothing is the old bracket tensored with the algebra, the
part with the `1`-smoothing is the old bracket again.
-/

namespace Canon

namespace UnorientedDiagram

/-- `D'` is `D` with one curl put in at the crossing `a`, whose `0`-resolution is `D` with one
extra small circle, and `a` comes after all crossings of `D`: the loop joins the slots `s` and
`s + 1` of `a` with `s` even, erasing `a` gives `D`, and `e` numbers the crossings of `D` inside
`D'` keeping their order.


-/
def IsSplitKink (D' D : UnorientedDiagram) (e : Fin D.numCrossings → Fin D'.numCrossings)
    (a : Fin D'.numCrossings) (s : Fin 4) : Prop :=
  D'.IsKink a s ∧ (s = 0 ∨ s = 2) ∧ D'.IsErasure {a} D e ∧ StrictMono e ∧ ∀ c, e c < a

end UnorientedDiagram

namespace LinkHomology

variable {D D' : UnorientedDiagram} (R : Type*) [CommRing R]

/-- The point of the diagram with a curl at `a` that lies on what a free circle of the diagram
without it becomes: the free circle of the same number, or, for the free circle that the
curl was put on, which is numbered last, the strand that goes straight on from the loop. -/
def kinkPoint (a : Fin D'.numCrossings) (s : Fin 4) (i : Fin D.numFreeCircles) : MarkedPoint D' :=
  if hi : (i : ℕ) < D'.numFreeCircles then .inr ⟨i, hi⟩ else .inl (D'.opposite (a, s))

/-- The identification of the bracket of the diagram without the curl with the part in which the
curl has the `1`-smoothing, that resolution of the curl being the old diagram.


-/
def kinkMerged (e : Fin D.numCrossings → Fin D'.numCrossings) (a : Fin D'.numCrossings)
    (s : Fin 4) : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R) :=
  transferChains R ∅ ∅ {a} {a} e (mapPoint e (kinkPoint a s))

/-- The chain `v ⊗ ℓ` of the diagram with a curl, for a chain `v` of the diagram without it and a
basis element `ℓ` of the algebra: it lies where the curl has the `0`-smoothing, with `ℓ` on the
small circle cut off by the curl and `v` on all other circles.


-/
def kinkTensor (e : Fin D.numCrossings → Fin D'.numCrossings) (a : Fin D'.numCrossings)
    (s : Fin 4) (ℓ : KhovanovLabel) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R) :=
  adjoinCircle R D' {a} {a} ∅ (.inl (a, s)) ℓ ∘ₗ kinkMerged R e a s

/-- The sum of the cube edges in the direction of one crossing `a`, without signs: it changes
the smoothing at `a` from `0` to `1`, merging two circles by the multiplication or splitting one
by the comultiplication at `h = t = 0`.


-/
def crossingDifferential (D : UnorientedDiagram) (a : Fin D.numCrossings) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    if a ∉ g.state ∧ g'.state = insert a g.state then
      KhovanovGenerator.edgeCoeff 0 0 a g g' else 0)

end LinkHomology

end Canon
