import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismLow.DimensionOne
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.Noncompact
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.Noncompact
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The noncompact cobordism hypothesis, for targets of any size

The theories on the noncompact part of the oriented surfaces are the Calabi–Yau objects of the
target, a symmetric monoidal complete 2-fold Segal space whose levels lie in an arbitrary universe,
to which the surfaces are lifted.
-/

universe w

open CategoryTheory HigherCat HigherBord Bundle
open CobordismLurie (liftGamma)
open CobordismProgram (PBordStrNcGamma isSymmetricMonoidalComplete_truncationOne)

namespace StandardForms.AnySize

/-- **The noncompact cobordism hypothesis, for targets of any size.** Let `C` be a symmetric
monoidal `(∞,2)`-category, of whatever universe.  Sending a functor `Z` to its value at the point,
with `η` its value on the disc from the circle to the empty 1-manifold and the fixed point given by
its values on the rotated discs, is a weak homotopy equivalence from the space of symmetric monoidal
functors from the lifted noncompact part of the oriented surfaces to `C` onto the space of
Calabi–Yau objects of `C`.  The first datum of such an object is a dualizable object: the value at a
point, of either orientation, is a weak homotopy equivalence from the oriented one-dimensional
theories, those on the lifted truncation of the noncompact part to objects and 1-morphisms, to the
dualizable objects.

Catalogue: qt-thm-w-std-anysize-noncompact-oriented

See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: C is a symmetric monoidal complete 2-fold Segal space in any universe, to which the small bordisms are lifted; oriented: for any universal orientation bundle over a CW complex; bordisms not completed; a dualizable object is given by its oriented theory (p.92), fixed points by families on BSO(2). -/
theorem noncompact_oriented {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E)) C).core ⟶
        (calabiYauSpace hE hC : SSet.{w}),
      φ ≫ (calabiYauSpace hE hC).ι = liftedEvalDiscs E C hC ∧
        IsWeakEquivalence φ ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)),
        ∃ ψ : (symmMonoidalFun (liftGamma.{w}
            (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E ⋙ NUpleSimplicialSpace.truncation 1 1))
            (C ⋙ NUpleSimplicialSpace.truncation 1 1)).core ⟶
            (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) :
              SSet.{w}),
          ψ ≫ (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
              liftedEvalOrientedPoint E C x b ∧
            IsWeakEquivalence ψ :=
  sorry

end StandardForms.AnySize
