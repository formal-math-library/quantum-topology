import Canon.HigherCat.DualizableCore.Sanity
import Canon.Published2.FullyDualizableClasses

/-!
# Tests of the equivalence classes of fully dualizable objects

The class of an object belongs to the set exactly when the object is fully dualizable.  For the
vector spaces over a field under the tensor product the classes are the dimensions, one for each
natural number; for the ordered monoid of natural numbers under addition there is only the class
of `0`.  An object with a class in the set need not be invertible.
-/

namespace Published2.FullyDualizableClasses.Test

universe u

open CategoryTheory Simplicial Opposite
open HigherCat

section General

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  (hA : IsSymmetricMonoidalComplete A)

/-- The class of an object belongs to the set exactly when the object is fully dualizable. -/
theorem mk_mem_classes_iff (x : (A.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ classes A hA ↔ IsFullyDualizable A x := by
  rw [← mem_fullyDualizableCore_vertex_iff A hA]
  constructor
  · rintro ⟨y, hy, h⟩
    exact (mem_fullyDualizableCore_iff_of_π₀_mk_eq A hA h).1 hy
  · exact fun h => ⟨x, h, rfl⟩

/-- In a symmetric monoidal `(∞, n)`-category with duals every class belongs to the set. -/
theorem classes_eq_univ (h : HasDuals A) : classes A hA = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  induction c using SSet.π₀.rec with | _ x => ?_
  exact (mk_mem_classes_iff A hA x).2 (isFullyDualizable_of_hasDuals A hA.1 h x)

end General

section Vect

variable (K : Type u) [Field K]

/-- Sending a natural number `n` to the class of the vector space `Kⁿ` is a bijection from the
natural numbers to the classes of fully dualizable vector spaces. -/
theorem bijOn_classes_vectGamma :
    Set.BijOn (fun n : ℕ => SSet.π₀.mk (X := ((vectGamma K).obj (1 : ℕ)).core)
        (vectGamma.object K (ModuleCat.of K (Fin n → K))))
      Set.univ (classes (vectGamma K)
        (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)) := by
  have hK := GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K
  refine ⟨fun n _ => ?_, fun n _ m _ h => ?_, ?_⟩
  · exact (mk_mem_classes_iff _ hK _).2 ((isFullyDualizable_vectGamma_object_iff K _).2
      inferInstance)
  · obtain ⟨e⟩ := (isEquivalentObj_vectGamma_object_iff K _ _).1
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hK.2 _) _ _).2 h)
    simpa using e.finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have : Module.Finite K (vectGamma.space K x) := (mem_fullyDualizableCore_vectGamma_iff K x).1 hx
    refine ⟨Module.finrank K (vectGamma.space K x), trivial,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (hK.2 _) _ _).1
        ((isEquivalentObj_vectGamma_iff K _ _).2 ⟨?_⟩)⟩
    exact (vectGamma.spaceObjectEquiv K _).trans
      (Module.finBasis K (vectGamma.space K x)).equivFun.symm

/-- The space of polynomials in one variable does not give a class of fully dualizable vector
spaces. -/
theorem mk_polynomial_notMem_classes :
    SSet.π₀.mk (vectGamma.object K (ModuleCat.of K (Polynomial K))) ∉ classes (vectGamma K)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) := fun h =>
  Polynomial.not_finite ((isFullyDualizable_vectGamma_object_iff K _).1
    ((mk_mem_classes_iff _ _ _).1 h))

end Vect

/-- In the ordered monoid of natural numbers under addition the class of `m` belongs to the set
exactly when `m = 0`. -/
theorem mk_mem_classes_nat_iff (m : ℕ) :
    SSet.π₀.mk (orderedGamma.object (Multiplicative.ofAdd m)) ∈
        classes (orderedGamma (Multiplicative ℕ))
          (isSymmetricMonoidalComplete_orderedGamma_partialOrder _) ↔ m = 0 := by
  rw [mk_mem_classes_iff, ← mem_fullyDualizableCore_vertex_iff]
  exact object_mem_fullyDualizableCore_orderedGamma_nat_iff m

/-- In the symmetric monoidal category of the line and the zero space the class of the zero space
belongs to the set: the zero space is its own dual. -/
theorem mk_zeroPoint_mem_classes :
    SSet.π₀.mk (X := (zeroLineGamma.obj (1 : ℕ)).core) (zeroLineNerve.zeroPoint 1) ∈
      classes zeroLineGamma isSymmetricMonoidalComplete_zeroLineGamma :=
  (mk_mem_classes_iff _ _ _).2 (isFullyDualizable_zeroLineGamma _)

end Published2.FullyDualizableClasses.Test
