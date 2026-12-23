import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Pointed maps into targets whose base levels are contractible

Restriction of pointed maps along a square is a weak equivalence when restriction of coherent
transformations along its two sides is one. If the coherent transformations out of the base of a
source form a contractible space, pointed maps are all coherent transformations.

## Main results

* `TangleGeneral.Local.isWeakEquivalence_pointedMap`: restriction along squares.
* `TangleGeneral.Local.isWeakEquivalence_forget`: pointed maps out of a source whose
  base has a contractible space of maps.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {C : NUpleSimplicialSpace.{u} N}

/-- Restriction of pointed maps along a square is a weak equivalence when restrictions of
coherent transformations along both of its sides are, the levels of the target being Kan
complexes. -/
theorem isWeakEquivalence_pointedMap {j : A₀ ⟶ A} {i : B₀ ⟶ B} (f₀ : B₀ ⟶ A₀) (f : B ⟶ A)
    (w : i ≫ f = f₀ ≫ j) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hf₀ : IsWeakEquivalence (coherentNat.precomp f₀ C))
    (hf : IsWeakEquivalence (coherentNat.precomp f C)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w C x) :=
  have := HigherCat.Bridge.kanComplex_coherentNat A hC
  have := HigherCat.Bridge.kanComplex_coherentNat A₀ hC
  have := HigherCat.Bridge.kanComplex_coherentNat B hC
  have := HigherCat.Bridge.kanComplex_coherentNat B₀ hC
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hf (isWeakEquivalence_id _) hf₀ _ _

/-- If the coherent transformations out of the base form a weakly contractible space, forgetting
the pointing is a weak equivalence. -/
theorem isWeakEquivalence_forget (j : A₀ ⟶ A) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : IsWeakEquivalence (toUnit (coherentNat A₀ C))) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.forget j C x) :=
  have := HigherCat.Bridge.kanComplex_coherentNat A hC
  have := HigherCat.Bridge.kanComplex_coherentNat A₀ hC
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_of_isWeakEquivalence_toUnit _ hA₀)

/-- The identity multi-simplex is a universal element of the presheaf of a representable. -/
def representableUniversal (a : Fin N → SimplexCategory) :
    UniversalElement (representablePresheaf.{u} a) (op a) where
  elt := ULift.up (𝟙 a)
  arrow p := p.down.op
  map_arrow p := ULift.ext _ _ (Category.comp_id p.down)
  arrow_map f := congrArg Quiver.Hom.op (Category.comp_id f.unop)

/-- Coherent transformations out of a representable are the level at its multi-index. -/
theorem isWeakEquivalence_evalAt_representable (a : Fin N → SimplexCategory)
    (G : NUpleSimplicialSpace.{u} N) :
    IsWeakEquivalence (coherentNat.evalAt (F := representable.{u} a) (G := G) (op a)
      (ULift.up (𝟙 a))) :=
  (representableUniversal a).isWeakEquivalence_evalAt G

/-- The map to the representable of the zero multi-index. -/
def toPoint (A₀ : NUpleSimplicialSpace.{u} N) : A₀ ⟶ representable.{u} (zeroIndex N) where
  app m :=
    { app := fun _ => TypeCat.ofHom fun _ => ULift.up (toZero m.unop)
      naturality := fun _ _ _ => rfl }
  naturality m m' f := by
    ext l x : 4
    exact ULift.ext _ _ (funext fun i => (SimplexCategory.eq_const_to_zero _).symm)

/-- The representable of the zero multi-index is a point at every level. -/
theorem isWeakEquivalence_toUnit_representable_zero (m : (Fin N → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((representable.{u} (zeroIndex N)).obj m)) := by
  have : IsIso (toUnit ((representable.{u} (zeroIndex N)).obj m)) := by
    refine ⟨SSet.const (ULift.up (toZero m.unop)), ?_, toUnit_unique _ _⟩
    ext l x
    exact ULift.ext _ _ (funext fun i => (SimplexCategory.eq_const_to_zero _).symm)
  exact isWeakEquivalence_of_isIso _

end TangleGeneral.Local
