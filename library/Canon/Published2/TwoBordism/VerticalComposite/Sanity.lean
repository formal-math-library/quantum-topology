/-
Tests of the vertical composition of classes of bordisms with corners.
-/
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Published2.TwoBordism.VerticalComposite

/-!
# Tests of the vertical composition

The composite of two classes is the class of any vertical gluing, the classes of cylinders are
units, the composition is associative, isomorphisms of bordisms are composed as diffeomorphisms, and
a twist of the annulus is undone by the inverse twist, though it is not the identity.
-/

namespace Published2.TwoBordism.VerticalCompositeSanity

open BordismB BordismB.TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}

/-- **Property.** The composite is the class of any vertical gluing of representatives. -/
theorem vcomp_mk_eq_mk {W : BordismB.TwoBordism S T} {W' : BordismB.TwoBordism T U}
    {X : BordismB.TwoBordism S U} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : IsVerticalGluing W W' X j j') : vcomp (Class.mk W) (Class.mk W') = Class.mk X :=
  (Class.IsVComp.eq_vcomp ⟨W, W', X, j, j', rfl, rfl, rfl, h⟩).symm

/-- **Property.** The composite is represented by a vertical gluing. -/
theorem exists_isVerticalGluing (f : Class S T) (g : Class T U) :
    ∃ (W : BordismB.TwoBordism S T) (W' : BordismB.TwoBordism T U) (X : BordismB.TwoBordism S U)
      (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier), Class.mk W = f ∧ Class.mk W' = g ∧
        Class.mk X = vcomp f g ∧ IsVerticalGluing W W' X j j' :=
  Class.isVComp_vcomp f g

/-- **Property.** The class of the cylinder over the target is a unit. -/
theorem vcomp_id (f : Class S T) : vcomp f (Class.id T) = f :=
  Class.vcomp_id f

/-- **Property.** The class of the cylinder over the source is a unit. -/
theorem id_vcomp (f : Class S T) : vcomp (Class.id S) f = f :=
  Class.id_vcomp f

/-- **Property.** The vertical composition is associative. -/
theorem vcomp_assoc (f : Class S T) (g : Class T U) (h : Class U V) :
    vcomp (vcomp f g) h = vcomp f (vcomp g h) :=
  Class.vcomp_assoc f g h

/-- **Value.** The mapping cylinders of isomorphisms compose as the isomorphisms. -/
theorem vcomp_ofDiffeo (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    vcomp (Class.ofDiffeo p) (Class.ofDiffeo q) = Class.ofDiffeo (p.trans q) :=
  Class.vcomp_ofDiffeo p q

/-- **Example.** A twist of the annulus is not the identity, and its composite with the inverse
twist is the identity. -/
theorem exists_twist : ∃ p : CollarDiffeo (cylinder circle) (cylinder circle),
    Class.ofDiffeo p ≠ Class.id (cylinder circle) ∧
      vcomp (Class.ofDiffeo p) (Class.ofDiffeo p.symm) = Class.id (cylinder circle) :=
  exists_collarDiffeo_circle_ne_id.1.imp fun p hp => ⟨hp, Class.vcomp_ofDiffeo_symm p⟩

end Published2.TwoBordism.VerticalCompositeSanity
