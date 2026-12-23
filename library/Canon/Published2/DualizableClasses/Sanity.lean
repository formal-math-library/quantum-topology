import Canon.Published2.DualizableClasses
import Canon.CobordismLow.DimensionOne.Sanity
import Canon.Published2.FullyDualizableClasses.Sanity

/-!
# Tests of the classes of dualizable objects

* Membership.  The class of an object belongs to the set exactly when the object is dualizable.
* The space of dualizable objects.  Its vertices are the objects whose classes belong to the set.
* Isomorphism classes.  Over a complete space the classes are the isomorphism classes of dualizable
  objects of the homotopy category.
* Full dualizability.  Over a complete space the classes are those of the fully dualizable objects.
* Examples.  Among the ordered natural numbers under addition only zero has a class in the set,
  among the ordered integers all do.  The class of a vector space belongs to the set exactly when
  its dimension is finite.
-/

namespace Published2.DualizableClasses.Tests

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace CobordismLow

section Segal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C)

/-- The class of an object belongs to the set exactly when the object is dualizable. -/
theorem mk_mem_dualizableClasses_iff (x : (C.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ dualizableClasses hC ↔ IsDualizable hC x := by
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  exact (nonempty_hasRightDual_hoSymmMonoidal_iff hC h).1 hy

/-- Every object is dualizable exactly when the set consists of all path components. -/
theorem dualizableClasses_eq_univ_iff :
    dualizableClasses hC = Set.univ ↔ ∀ x : (C.obj (1 : ℕ)).Obj, IsDualizable hC x := by
  refine ⟨fun h x => (mk_mem_dualizableClasses_iff hC x).1 (h ▸ Set.mem_univ _), fun h => ?_⟩
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact (mk_mem_dualizableClasses_iff hC x).2 (h x)

end Segal

section Complete

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidalComplete C)

/-- The vertices of the space of dualizable objects are the objects whose classes belong to the
set. -/
theorem mk_mem_dualizableClasses_iff_mem_dualizableCore (x : (C.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ dualizableClasses hC.1 ↔ x ∈ (dualizableCore hC).obj (op ⦋0⦌) :=
  (mk_mem_dualizableClasses_iff hC.1 x).trans (mem_dualizableCore_vertex_iff hC x).symm

/-- The classes of dualizable objects of a symmetric monoidal `(∞, 1)`-category are its classes of
fully dualizable objects. -/
theorem dualizableClasses_eq_classes :
    dualizableClasses hC.1 = FullyDualizableClasses.classes C hC := by
  refine Set.ext fun c => ?_
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact ((mk_mem_dualizableClasses_iff hC.1 x).trans
    (isDualizable_iff_isFullyDualizable hC.1 x)).trans
    (FullyDualizableClasses.Test.mk_mem_classes_iff C hC x).symm

/-- Two dualizable objects have the same class exactly when they are isomorphic in the homotopy
category. -/
theorem mk_eq_mk_iff_nonempty_iso {x y : (C.obj (1 : ℕ)).Obj} (hx : IsDualizable hC.1 x) :
    (∃ c ∈ dualizableClasses hC.1, SSet.π₀.mk x = c ∧ SSet.π₀.mk y = c) ↔
      Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  constructor
  · rintro ⟨c, -, rfl, h⟩
    exact nonempty_hoCat_iso_of_π₀_mk_eq h.symm
  · rintro ⟨i⟩
    exact ⟨_, (mk_mem_dualizableClasses_iff hC.1 x).2 hx, rfl,
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) x y).1
        (isEquivalentObj_of_hoCat_iso (hC.2 _) i)).symm⟩

end Complete

section Examples

/-- Among the natural numbers under addition, ordered by size, only zero has a class in the set. -/
theorem dualizableClasses_orderedGamma_nat :
    dualizableClasses (isSymmetricMonoidal_orderedGamma (Multiplicative ℕ)) =
      {SSet.π₀.mk (orderedGamma.object 1)} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ((mk_mem_dualizableClasses_iff _ _).2 ((isDualizable_orderedGamma_iff _).2 isUnit_one)))
  rintro _ ⟨x, hx, rfl⟩
  rw [← orderedGamma.object_element x, isDualizable_orderedGamma_iff, isUnit_iff_eq_one] at hx
  exact congrArg SSet.π₀.mk ((orderedGamma.object_element x).symm.trans
    (congrArg orderedGamma.object hx))

/-- One is a natural number whose class does not belong to the set. -/
theorem mk_one_notMem_dualizableClasses_orderedGamma_nat :
    SSet.π₀.mk (orderedGamma.object (Multiplicative.ofAdd 1)) ∉
      dualizableClasses (isSymmetricMonoidal_orderedGamma (Multiplicative ℕ)) := fun h =>
  one_ne_zero ((isDualizable_orderedGamma_nat_iff 1).1 ((mk_mem_dualizableClasses_iff _ _).1 h))

/-- Every integer under addition, ordered by size, has a class in the set. -/
theorem dualizableClasses_orderedGamma_int :
    dualizableClasses (isSymmetricMonoidal_orderedGamma (Multiplicative ℤ)) = Set.univ :=
  (dualizableClasses_eq_univ_iff _).2 fun c => by
    rw [← orderedGamma.object_element c]
    exact (isDualizable_orderedGamma_iff _).2 (Group.isUnit _)

variable (K : Type u) [Field K]

/-- The class of a vector space belongs to the set exactly when its dimension is finite. -/
theorem mk_mem_dualizableClasses_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ dualizableClasses (isSymmetricMonoidal_vectGamma K) ↔
      Module.Finite K (vectGamma.space K x) :=
  (mk_mem_dualizableClasses_iff _ x).trans (isDualizable_vectGamma_iff K x)

end Examples

end Published2.DualizableClasses.Tests
