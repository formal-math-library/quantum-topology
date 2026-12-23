import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The cube of resolutions of a link diagram

The Khovanov bracket of an unoriented diagram is the cube of its resolutions, flattened to one
free module with a differential.  Its basis consists of a state together with a label on each
circle of that state.  An edge of the cube merges two circles by the multiplication or splits
one by the comultiplication of the algebra with parameters `h` and `t`.
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The circle through a slot in the state whose `B`-smoothed crossings are `B`, as the set of
slots on it. -/
def circleSlots (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Finset (Fin D.numCrossings × Fin 4) :=
  closureUnder D.edge (D.smoothPartner B) x

/-- The circles of the smoothed diagram in the state `B`: those through the crossings, each given
by the set of its slots, and the free circles.


-/
abbrev Circle (B : Finset (Fin D.numCrossings)) : Type :=
  {C : Finset (Fin D.numCrossings × Fin 4) // C ∈ Finset.univ.image (D.circleSlots B)} ⊕
    Fin D.numFreeCircles

/-- The circle of the state `B` that passes through the slot `x`. -/
def circleThrough (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    D.Circle B :=
  .inl ⟨D.circleSlots B x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

end UnorientedDiagram

namespace LinkHomology

open UnorientedDiagram

/-- A generator of the Khovanov bracket: a complete smoothing of the diagram with each of its
circles labelled `1` or `x`.


-/
structure KhovanovGenerator (D : UnorientedDiagram) where
  /-- The crossings with the `1`-smoothing. -/
  state : Finset (Fin D.numCrossings)
  /-- The label of each circle. -/
  label : D.Circle state → KhovanovLabel

namespace KhovanovGenerator

variable {D : UnorientedDiagram}

/-- A generator is the same thing as a state and a labelling of its circles. -/
def equivSigma (D : UnorientedDiagram) :
    KhovanovGenerator D ≃ Σ B : Finset (Fin D.numCrossings), (D.Circle B → KhovanovLabel) where
  toFun g := ⟨g.state, g.label⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : DecidableEq (KhovanovGenerator D) := (equivSigma D).decidableEq

instance : Fintype (KhovanovGenerator D) := Fintype.ofEquiv _ (equivSigma D).symm

/-- The unnormalised height of a generator: the number of `1`-smoothings.

-/
def bracketHeight (g : KhovanovGenerator D) : ℤ := g.state.card

/-- The unnormalised quantum degree of a generator: the degrees of its labels plus the height.

-/
def bracketDegree (g : KhovanovGenerator D) : ℤ := (∑ C, (g.label C).degree) + g.state.card

variable {R : Type*} [CommRing R]

/-- The two generators carry the same label on every circle that avoids the crossing `a`. -/
def AgreeAwayFrom (a : Fin D.numCrossings) (g g' : KhovanovGenerator D) : Prop :=
  (∀ x, D.circleThrough g.state x ≠ D.circleThrough g.state (a, 0) →
      D.circleThrough g.state x ≠ D.circleThrough g.state (a, 2) →
      g.label (D.circleThrough g.state x) = g'.label (D.circleThrough g'.state x)) ∧
    ∀ i, g.label (.inr i) = g'.label (.inr i)

instance (a : Fin D.numCrossings) (g g' : KhovanovGenerator D) :
    Decidable (AgreeAwayFrom a g g') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The coefficient of the target in the image of the source under the unsigned cube edge at the
crossing `a`, for the algebra with parameters `h` and `t`. Slots `0` and `2` lie on the arcs at
`a` in either smoothing: if their circles differ at the source the edge merges them, and if
they differ at the target it splits one. -/
def edgeCoeff (h t : R) (a : Fin D.numCrossings) (g g' : KhovanovGenerator D) : R :=
  let l := fun s : Fin 4 => g.label (D.circleThrough g.state (a, s))
  let l' := fun s : Fin 4 => g'.label (D.circleThrough g'.state (a, s))
  if AgreeAwayFrom a g g' then
    if D.circleThrough g.state (a, 0) ≠ D.circleThrough g.state (a, 2) then
      frobeniusMul h t (l 0) (l 2) (l' 0)
    else if D.circleThrough g'.state (a, 0) ≠ D.circleThrough g'.state (a, 2) then
      frobeniusComul h t (l 0) (l' 0) (l' 2)
    else 0
  else 0

/-- The matrix entry of the differential: the signed sum of the cube edges from `g` to `g'`. -/
def differentialCoeff (h t : R) (g g' : KhovanovGenerator D) : R :=
  ∑ a, if a ∉ g.state ∧ g'.state = insert a g.state then
    (-1) ^ (g.state.filter fun b => a < b).card * edgeCoeff h t a g g' else 0

end KhovanovGenerator

variable (R : Type*) [CommRing R] (D : UnorientedDiagram)

open KhovanovGenerator in
/-- The differential of the Khovanov bracket, deformed by `h` and `t`, on the free module on all
generators. It is the sum over the cube's edges `B → B ∪ {a}` of the multiplication where two
circles merge and the comultiplication where one splits, the identity on the other circles,
times `-1` to the number of crossings after `a` in `B`.



-/
def bracketDifferential (h t : R) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g => differentialCoeff h t g g')

/-- The chains supported on the generators with the property `P`: the span of those generators
inside the free module on all generators. -/
def supportedChains (P : KhovanovGenerator D → Prop) : Submodule R (KhovanovGenerator D → R) where
  carrier := {v | ∀ g, ¬ P g → v g = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw g hg := by simp [hv g hg, hw g hg]
  smul_mem' c v hv g hg := by simp [hv g hg]

end LinkHomology

end Canon
