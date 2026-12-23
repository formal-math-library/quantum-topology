import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Complexes of graded pieces

An object of a triangulated category with a finite filtration has a complex of graded pieces, whose
differentials are the boundary maps between neighbouring pieces.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson

/-- The mapping cones of the maps of a natural transformation between functors whose values are
complexes. -/
def coneFunctor {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    {F G : C ⥤ CochainComplex D ℤ} (φ : F ⟶ G) : C ⥤ CochainComplex D ℤ where
  obj E := CochainComplex.mappingCone (φ.app E)
  map f := CochainComplex.mappingCone.map _ _ (F.map f) (G.map f) (φ.naturality f).symm
  map_id E := by simp [CochainComplex.mappingCone.map_id]
  map_comp f g := by
    simp only [Functor.map_comp]
    exact CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The object `F` has a finite filtration with steps `T p` whose graded pieces are the terms
`K.X p`, shifted by `-p`, and the differentials of `K` are the boundary maps between neighbouring
pieces.

See more: webster-williamson-geometric-construction-colored p.12 -/
def IsGradedComplex {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (F : C) (K : CochainComplex C ℤ) :
    Prop :=
  ∃ (T : ℤ → C) (i : ∀ p, T (p + 1) ⟶ T p) (g : ∀ p, T p ⟶ (K.X p)⟦-p⟧)
    (δ : ∀ p, (K.X p)⟦-p⟧ ⟶ (T (p + 1))⟦(1 : ℤ)⟧),
    (∀ p, Triangle.mk (i p) (g p) (δ p) ∈ distTriang C) ∧
    (∀ p, δ p ≫ (shiftFunctor C 1).map (g (p + 1)) = (shiftFunctor C (-p)).map (K.d p (p + 1)) ≫
      (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (K.X (p + 1))) ∧
    ∃ a b, (∀ p < a, IsZero (K.X p)) ∧ (∀ p ≥ b, IsZero (T p)) ∧ Nonempty (T a ≅ F)

end WebsterWilliamson
