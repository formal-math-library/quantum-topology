import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifiedTower
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictExhaustive

/-!
# Functors and transformations exhaust the morphisms of replaced strings of grids

A levelwise weak equivalence of the spaces of strings of grids into an injectively fibrant diagram
induces weak equivalences on the iterated spaces of morphisms, so there functors still reach every
component of 3-morphisms and transformations are the components of 4-morphisms, which are
contractible.

## Main results

* `CellLabels4.surjective_π₀_replacedThree`, `CellLabels4.bijective_π₀_replacedFour`,
  `CellLabels4.isWeakEquivalence_replacedFour_component`;
* `CellLabels4.surjective_π₀_classifiedThree`, `CellLabels4.bijective_π₀_classifiedFour`,
  `CellLabels4.isWeakEquivalence_classifiedFour_component`: the same after classifying along
  the lengths of strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

/-- A map of spaces that is a weak equivalence keeps families of objects meeting every
component. -/
theorem surjective_π₀_objectMap {n : ℕ} {Y Z : MultiSimplicialSpace.{u} n} {Φ : Y ⟶ Z}
    (hΦ : IsLevelwiseWeakEquivalence Φ) {ι : Sort*} {P : ι → Y.Object}
    (hP : Function.Surjective fun a ↦ SSet.π₀.mk (P a)) :
    Function.Surjective fun a ↦ SSet.π₀.mk (Object.map Φ (P a)) := fun c ↦ by
  obtain ⟨d, rfl⟩ := (hΦ _).bijective_mapπ₀.2 c
  obtain ⟨a, rfl⟩ := hP d
  exact ⟨a, (SSet.mapπ₀_mk _ _).symm⟩

/-- A map of spaces that is a weak equivalence keeps families of objects that are the
components. -/
theorem bijective_π₀_objectMap {n : ℕ} {Y Z : MultiSimplicialSpace.{u} n} {Φ : Y ⟶ Z}
    (hΦ : IsLevelwiseWeakEquivalence Φ) {ι : Sort*} {P : ι → Y.Object}
    (hP : Function.Bijective fun a ↦ SSet.π₀.mk (P a)) :
    Function.Bijective fun a ↦ SSet.π₀.mk (Object.map Φ (P a)) :=
  ⟨fun _ _ h ↦ hP.1 ((hΦ _).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))),
    surjective_π₀_objectMap hΦ hP.2⟩

/-- A weak equivalence into an injectively fibrant space keeps contractible components of
objects. -/
theorem isWeakEquivalence_component_objectMap {n : ℕ} {Y Z : MultiSimplicialSpace.{u} n}
    {Φ : Y ⟶ Z} (hΦ : IsLevelwiseWeakEquivalence Φ) (hY : ∀ l, SSet.KanComplex (Y.obj l))
    (hZ : IsInjectivelyFibrant Z) (y : Y.Object)
    (h : Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk y} : SSet))) :
    Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (Object.map Φ y)} : SSet)) :=
  have := hY (op (MultiSimplex.zero n))
  have := hZ.kanComplex_obj (op (MultiSimplex.zero n))
  isWeakEquivalence_terminal_componentsSubcomplex (hΦ _) y h

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}
  {X : GammaSpace.{u + 1} 4} {η : G.stringSpace ⟶ X}

namespace GridDiagram

variable (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η) (x y : (G.stringSpace.level 1).Object)
  (M N : (Hom x y).Object)

include hG hB hX hη

/-- A comparison induces weak equivalences on the spaces of 2-morphisms. -/
theorem isLevelwiseWeakEquivalence_comparison₂ :
    IsLevelwiseWeakEquivalence (mapHom (mapHom (pointComparison η) x y) M N) :=
  isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant
      (isLevelwiseWeakEquivalence_pointComparison hη) (fun _ ↦ G.kanComplex_stringSpace _)
      (hasFibrantEnds_stringSpace hG) (hX.gammaLevel _) x y)
    (kanComplex_hom (hasFibrantEnds_stringSpace hG) x y) (hasFibrantEnds_hom hG hB)
    (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _)) M N

/-- A comparison induces weak equivalences on the spaces of 3-morphisms. -/
theorem isLevelwiseWeakEquivalence_comparison₃ (f g : (Hom M N).Object) :
    IsLevelwiseWeakEquivalence (mapHom (mapHom (mapHom (pointComparison η) x y) M N) f g) :=
  isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_comparison₂ hG hB hX hη x y M N)
    (kanComplex_hom (hasFibrantEnds_hom hG hB) M N) (hasFibrantEnds_hom₂ hG hB M N)
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _))) f g

/-- A comparison induces weak equivalences on the spaces of 4-morphisms. -/
theorem isLevelwiseWeakEquivalence_comparison₄ (f g : (Hom M N).Object)
    (α β : (Hom f g).Object) :
    IsLevelwiseWeakEquivalence
      (mapHom (mapHom (mapHom (mapHom (pointComparison η) x y) M N) f g) α β) :=
  isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_comparison₃ hG hB hX hη x y M N f g)
    (kanComplex_hom (hasFibrantEnds_hom₂ hG hB M N) f g) (hasFibrantEnds_hom₃ hG hB f g)
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _
      (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _)))) α β

end GridDiagram

namespace CellLabels4

variable {L : CellLabels4 S G} (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts)
  (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) {A B : S.Obj}
  {C D : S.One A B} {M N : S.Two C D}

include hG hB hX hη

/-- In a replacement functors reach every component of 3-morphisms between two bimodule
categories. -/
theorem surjective_π₀_replacedThree (hL : L.IsExhaustive) (M N : S.Two C D) :
    Function.Surjective fun F : S.Three M N ↦ SSet.π₀.mk (Object.map
      (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) (L.stringThree F)) :=
  surjective_π₀_objectMap (isLevelwiseWeakEquivalence_comparison₃ hG hB hX hη _ _ _ _ _ _)
    (surjective_π₀_stringThree hL M N)

/-- In a replacement transformations are the components of 4-morphisms between two functors. -/
theorem bijective_π₀_replacedFour (hL : L.IsExhaustive) (F F' : S.Three M N) :
    Function.Bijective fun f : F.1 ⟶ F'.1 ↦ SSet.π₀.mk (Object.map
      (mapHom (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) _ _) (L.stringFour f)) :=
  bijective_π₀_objectMap (isLevelwiseWeakEquivalence_comparison₄ hG hB hX hη _ _ _ _ _ _ _ _)
    (bijective_π₀_stringFour hL F F')

/-- In a replacement the component of the 4-morphism of a transformation is contractible. -/
theorem isWeakEquivalence_replacedFour_component {F F' : S.Three M N} (f : F.1 ⟶ F'.1) :
    Canon.IsWeakEquivalence (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (Object.map
      (mapHom (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) _ _)
        (L.stringFour f))} : SSet)) :=
  isWeakEquivalence_component_objectMap
    (isLevelwiseWeakEquivalence_comparison₄ hG hB hX hη _ _ _ _ _ _ _ _)
    (kanComplex_hom (hasFibrantEnds_hom₃ hG hB _ _) _ _)
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _)))))
    (L.stringFour f) (isWeakEquivalence_stringFour_component f)

section Classified

variable {W : MultiSimplicialSpace.{u + 1} 4}
  [∀ l, SSet.Quasicategory ((directionVertices 2 (X.level 1)).obj l)]
  [∀ (a b : (X.level 1).Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
  [∀ (a b : (X.level 1).Object) (f g : (Hom a b).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
  {v : classify 2 (X.level 1) ⟶ W} (hv : IsLevelwiseWeakEquivalence v)
  (hW : IsInjectivelyFibrant W)

include hv hW

/-- After classifying along the lengths of strings, functors still reach every component of
3-morphisms. -/
theorem surjective_π₀_classifiedThree (hL : L.IsExhaustive) (M N : S.Two C D) :
    Function.Surjective fun F : S.Three M N ↦ SSet.π₀.mk (Object.map
      (classifiedThree v _ _ _ _ (hX.gammaLevel _) _ _) (Object.map
        (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) (L.stringThree F))) :=
  surjective_π₀_objectMap (isLevelwiseWeakEquivalence_classifiedThree v _ _ _ _ (hX.gammaLevel _)
      _ _ hv hW (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1)
      (hasFibrantEnds_classify_strings hG hX hη) (hasFibrantEnds_classify_hom hG hB hX hη _ _))
    (surjective_π₀_replacedThree hG hB hX hη hL M N)

/-- After classifying along the lengths of strings, transformations are still the components of
4-morphisms. -/
theorem bijective_π₀_classifiedFour (hL : L.IsExhaustive) (F F' : S.Three M N) :
    Function.Bijective fun f : F.1 ⟶ F'.1 ↦ SSet.π₀.mk (Object.map
      (mapHom (classifiedThree v _ _ _ _ (hX.gammaLevel _) _ _) _ _) (Object.map
        (mapHom (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) _ _)
          (L.stringFour f))) :=
  bijective_π₀_objectMap (isLevelwiseWeakEquivalence_classifiedFour v _ _ _ _ (hX.gammaLevel _)
      _ _ hv hW (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1)
      (hasFibrantEnds_classify_strings hG hX hη) (hasFibrantEnds_classify_hom hG hB hX hη _ _) _ _)
    (bijective_π₀_replacedFour hG hB hX hη hL F F')

/-- After classifying along the lengths of strings, the component of the 4-morphism of a
transformation is still contractible. -/
theorem isWeakEquivalence_classifiedFour_component {F F' : S.Three M N} (f : F.1 ⟶ F'.1) :
    Canon.IsWeakEquivalence (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (Object.map
      (mapHom (classifiedThree v _ _ _ _ (hX.gammaLevel _) _ _) _ _) (Object.map
        (mapHom (mapHom (mapHom (mapHom (pointComparison η) _ _) _ _) _ _) _ _)
          (L.stringFour f)))} : SSet)) :=
  isWeakEquivalence_component_objectMap
    (isLevelwiseWeakEquivalence_classifiedFour v _ _ _ _ (hX.gammaLevel _)
      _ _ hv hW (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1)
      (hasFibrantEnds_classify_strings hG hX hη) (hasFibrantEnds_classify_hom hG hB hX hη _ _) _ _)
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _
      (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _))))).kanComplex_obj
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hW))))
    _ (isWeakEquivalence_replacedFour_component hG hB hX hη f)

end Classified

end CellLabels4

end BraidedDualizability.BrTensModel

end
