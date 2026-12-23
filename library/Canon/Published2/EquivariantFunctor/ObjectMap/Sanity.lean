/-
Tests for the images of equivariant objects under equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Basic.Sanity
import Canon.Published2.EquivariantFunctor.ObjectMap

/-!
# Tests for `Published2.EquivariantFunctor.mapObj`

* On functors from a point, it is the composition with the given functor.
* An equivariant map sends fixed points to fixed points.
* The functor given by a character of the group divides the characters that are the equivariant
  objects by it.
-/

namespace Published2.EquivariantizationSanity

open CategoryTheory TensorCat EquivariantFunctor EquivariantFunctorSanity

universe w v v' u u'

/-- An equivariant object is an equivariant functor from a point, and its image is the composite
with the given functor. -/
theorem nonempty_mapObj_iso {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}
    (F : EquivariantFunctor T T')
    (P : EquivariantFunctor (CategoryGroupAction.trivial G (Discrete PUnit.{1})) T) :
    Nonempty (F.mapObj ((pointEquivalence T).functor.obj P) ≅
      (pointEquivalence T').functor.obj (P.comp F)) := by
  refine ⟨EquivariantObject.isoMk (Iso.refl (F.functor.obj (P.functor.obj ⟨⟨⟩⟩))) fun g => ?_⟩
  simp [EquivariantFunctor.mapObj, EquivariantFunctor.comp, pointEquivalence]

section Discrete

variable {G : Type w} [Group G] {X : Type u} {Y : Type u'} [MulAction G X] [MulAction G Y]

/-- The equivariant objects of the discrete category of a set with an action of `G` are the fixed
points. -/
theorem exists_equivariantObject_iff (x : X) :
    (∃ P : EquivariantObject (CategoryGroupAction.ofMulAction G X), P.obj = ⟨x⟩) ↔
      x ∈ MulAction.fixedPoints G X := by
  constructor
  · rintro ⟨P, hP⟩ g
    have h := Discrete.eq_of_hom (P.u g).hom
    change g • P.obj.as = P.obj.as at h
    rwa [hP] at h
  · exact fun h => ⟨⟨⟨x⟩, fun g => Discrete.eqToIso (h g), fun _ _ => Subsingleton.elim _ _⟩, rfl⟩

/-- An equivariant functor between the discrete categories sends fixed points to fixed points. -/
theorem obj_mem_fixedPoints (F : EquivariantFunctor (CategoryGroupAction.ofMulAction G X)
    (CategoryGroupAction.ofMulAction G Y)) {x : X} (hx : x ∈ MulAction.fixedPoints G X) :
    (F.functor.obj ⟨x⟩).as ∈ MulAction.fixedPoints G Y := by
  obtain ⟨P, hP⟩ := (exists_equivariantObject_iff x).2 hx
  exact (exists_equivariantObject_iff _).1 ⟨F.mapObj P, congrArg F.functor.obj hP⟩

end Discrete

section Character

variable {G : Type w} [Group G] {A : Type u} [CommGroup A]

/-- The object of the category with one object and the elements of `A` as morphisms, with the
multiplications by the values of a homomorphism, as an equivariant object for the trivial action. -/
def charObj (c : G →* A) :
    EquivariantObject (CategoryGroupAction.trivial G (SingleObj A)) where
  obj := SingleObj.star A
  u g := (mulIso (c g)).app (SingleObj.star A)
  comm g h := by
    change c (g * h) * 1 = c g * c h
    rw [mul_one, map_mul]

/-- The functor given by a character divides the character of an equivariant object by it. -/
theorem mapObj_ofHom_charObj (c c' : G →* A) :
    (ofHom c).mapObj (charObj c') = charObj (c' / c) := by
  have h (g : G) : ((ofHom c).mapObj (charObj c')).u g = (charObj (c' / c)).u g := by
    ext
    change c' g * (c g)⁻¹ = c' g / c g
    rw [div_eq_mul_inv]
  unfold EquivariantFunctor.mapObj charObj at h ⊢
  congr
  exact funext h

end Character

end Published2.EquivariantizationSanity
