import Canon.Published3.HigherCat.GammaTensor
import Canon.Lemmas.Links3.HigherCat.GammaExamples

/-!
# Tests for the tensor product of a special Γ-category

For the Γ-category of the tuples of elements of a commutative monoid, with only identity morphisms,
the tensor product is the addition and the unit is zero. For the one with one object the tensor
product of two endomorphisms of the object is their sum.

In general, the tensor product is determined up to isomorphism by its composite with the functor
from the objects over `⟨2⟩` to pairs, every object over `⟨0⟩` gives the unit, and tensor product and
unit belong to a symmetric monoidal structure.
-/

namespace Published3

namespace GammaTensorSanity

universe v u

open CategoryTheory HigherCat GammaCategory

section Monoid

variable {M : Type u} [AddCommMonoid M]

/-- For tuples of elements of a commutative monoid the tensor product is the addition. -/
theorem tensor_obj_discreteGamma (a b : M) :
    (tensor (segalDiagram_discreteGamma M)).obj
      (Discrete.mk fun _ : Fin 1 => a, Discrete.mk fun _ : Fin 1 => b) =
        Discrete.mk fun _ : Fin 1 => a + b :=
  tensorFunctor_obj_discreteGamma a b

/-- For the one-object categories of tuples the tensor product of endomorphisms is the addition. -/
theorem tensor_map_loopGamma {x y : gammaLevel (loopGamma M) 1 × gammaLevel (loopGamma M) 1}
    (a b : Fin 1 → M) :
    (tensor (segalDiagram_loopGamma M)).map (X := x) (Y := y) (a, b) = a + b :=
  tensorFunctor_map_loopGamma a b

/-- For tuples of elements of a commutative monoid the unit is zero. -/
theorem unit_discreteGamma (M : Type u) [AddCommMonoid M] :
    unit (segalDiagram_discreteGamma M) = Discrete.mk fun _ : Fin 1 => (0 : M) := by
  have h : ∀ (a : Fin 0 → M) (j : Fin 1), gammaPush gammaFromZero.hom.toFun a j = 0 := fun a j => by
    simp [gammaPush]
  exact Discrete.ext (funext fun j =>
    h (SegalDiagram.lift (segalDiagram_discreteGamma M) Fin.elim0).as j)

end Monoid

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P)

/-- The tensor product is determined up to isomorphism: the tensor product of the two components of
an object over `⟨2⟩` is the value of the fold map at this object. -/
theorem nonempty_iso_tensor_iff (T : gammaLevel P 1 × gammaLevel P 1 ⥤ gammaLevel P 1) :
    Nonempty (T ≅ tensor hP) ↔ Nonempty
      ((P.map (SegalGamma.segalMorphism 2 0)).toFunctor.prod'
        (P.map (SegalGamma.segalMorphism 2 1)).toFunctor ⋙ T ≅ (P.map (foldMap 2)).toFunctor) := by
  rw [show foldMap 2 = gammaFold from SegalGamma.hom_ext (by decide)]
  have := SegalDiagram.isEquivalence_pair hP
  let e := (SegalDiagram.pair P).asEquivalence
  constructor
  · rintro ⟨i⟩
    exact ⟨Functor.isoWhiskerLeft _ i ≪≫ SegalDiagram.pairIso hP⟩
  · rintro ⟨i⟩
    exact ⟨(Functor.leftUnitor T).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm T ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse i⟩

/-- Every object over `⟨0⟩` gives the unit. -/
theorem nonempty_unit_iso (W : gammaLevel P 0) :
    Nonempty (unit hP ≅ (P.map (foldMap 0)).toFunctor.obj W) := by
  rw [show foldMap 0 = gammaFromZero from SegalGamma.hom_ext (by decide)]
  exact ⟨(gammaPr P gammaFromZero).mapIso (SegalDiagram.zeroIso hP _ W)⟩

/-- The tensor product and the unit belong to a symmetric monoidal structure. -/
theorem exists_symmetricCategory :
    ∃ (m : MonoidalCategory (gammaLevel P 1)) (_ : SymmetricCategory (gammaLevel P 1)),
      MonoidalCategory.tensor (gammaLevel P 1) = tensor hP ∧ m.tensorUnit = unit hP :=
  ⟨SegalDiagram.monoidalCategory hP, SegalDiagram.symmetricCategory hP, rfl, rfl⟩

end GammaTensorSanity

end Published3
