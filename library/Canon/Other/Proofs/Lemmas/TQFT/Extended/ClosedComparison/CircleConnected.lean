import Canon.Other.Proofs.Lemmas.TQFT.Extended.Reach
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Two elbows close up to one circle

The composite of a bordism from the empty object to two points with one back to the empty object is
connected if both are made of arcs: each is one arc, and the arcs meet at the two points. In a
model of a presentation this is the circle made of the coevaluation and the evaluation.

## Main results

* `MooreBordism.isConnected_comp_of_isArcs`: the composite is connected.
* `MooreBordism.connectedSpace_comp_of_isArcs`: its curve is a connected space.
* `BordismPoints.carrier_disjUnion_of_diffeo_point`: the sum of two points has two points.
-/

open Set

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε]

namespace BordismPoints

/-- A sum of two objects diffeomorphic to points has two points. -/
theorem carrier_disjUnion_of_diffeo_point {U U' : BordismPoints ε} {a a' : ε}
    (d : U.DiffeoRep (point a)) (d' : U'.DiffeoRep (point a')) :
    (U.disjUnion U').toSubmanifold.carrier =
      {pointTags.left.toFun (d.invFun 0), pointTags.right.toFun (d'.invFun 0)} := by
  have key : ∀ {V : BordismPoints ε} {b : ε} (f : V.DiffeoRep (point b)),
      V.toSubmanifold.carrier = {f.invFun 0} := fun {V b} f ↦
    Subset.antisymm (fun x hx ↦ by
        rw [mem_singleton_iff, ← f.left_inv hx,
          show f.toFun x = 0 from f.isSignedMap_toFun.1 hx])
      (singleton_subset_iff.2 (f.isSignedMap_invFun.1 rfl))
  change pointTags.left.toFun '' U.toSubmanifold.carrier ∪
    pointTags.right.toFun '' U'.toSubmanifold.carrier = _
  rw [key d, key d', image_singleton, image_singleton, singleton_union]

end BordismPoints

namespace MooreBordism

variable {X : BordismPoints ε} {c : MooreBordism BordismPoints.empty X}
  {e : MooreBordism X BordismPoints.empty} {P Q : BordismAmbient}

/-- Two bordisms made of arcs between the empty object and two points compose to a connected
one. -/
theorem isConnected_comp_of_isArcs (hc : c.IsArcs) (he : e.IsArcs)
    (hX : X.toSubmanifold.carrier = {P, Q}) :
    IsConnected (c.comp e).toSubmanifold.carrier := by
  have hP : P ∈ X.toSubmanifold.carrier := hX.symm.subset (mem_insert _ _)
  have hjoin : (c.length, P) ∈ c.toSubmanifold.carrier :=
    (c.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hP⟩
  have hcc : IsPreconnected c.toSubmanifold.carrier := by
    refine isPreconnected_of_isArcs hc (z := Sum.inr P) (z' := Sum.inr Q) hP ?_
    rintro (w | w) hw
    · exact hw.elim
    · exact (hX.subset hw).imp (congrArg Sum.inr) (congrArg Sum.inr)
  have hec : IsPreconnected e.toSubmanifold.carrier := by
    refine isPreconnected_of_isArcs he (z := Sum.inl P) (z' := Sum.inl Q) hP ?_
    rintro (w | w) hw
    · exact (hX.subset hw).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact hw.elim
  exact ⟨⟨(c.length, P), Or.inl ⟨le_rfl, hjoin⟩⟩,
    isPreconnected_comp_left c e hec (fun q hq ↦ ⟨_, hcc, subset_rfl, hq, P, hjoin⟩) ⟨P, hP⟩⟩

/-- The curve made of two such bordisms is a connected space. -/
theorem connectedSpace_comp_of_isArcs (hc : c.IsArcs) (he : e.IsArcs)
    (hX : X.toSubmanifold.carrier = {P, Q}) :
    ConnectedSpace (c.comp e).toSubmanifold.Space :=
  isConnected_iff_connectedSpace.1 (isConnected_comp_of_isArcs hc he hX)

end MooreBordism

end Canon
