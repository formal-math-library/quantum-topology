import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Replaced
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Chains
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.ColumnSegal

/-!
# The classified strings of grids are Segal spaces in the directions of grids

Where the classification along the lengths of strings commutes with fixing an index of grids and
fixing an index keeps injective fibrancy, the classified strings of a Segal diagram of grids are,
over one point, Segal spaces in both directions of grids and their Segal maps are weak
equivalences: with an index fixed these are the theorems on diagrams of strings.

## Main results

* `GridDiagram.isWeakEquivalence_segalMap_classify`
* `GridDiagram.isSegalSpace_firstDirection_classify`,
  `GridDiagram.isSegalSpace_secondDirection_classify`
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel

open Canon Universe MultiSimplicialSpace

/-- The Segal maps of a restricted diagram are Segal maps of the diagram. -/
theorem segalMap_restrictIndices (F : MultiSimplex 3 ⥤ MultiSimplex 4) (Y : GammaSpace.{w} 4)
    (m : ℕ) (k : (MultiSimplex 3)ᵒᵖ) :
    (restrictIndices F Y).segalMap m k = Y.segalMap m (F.op.obj k) := by
  refine Pi.hom_ext _ _ fun β ↦ (Pi.lift_π _ β).trans (Eq.trans ?_ (Pi.lift_π _ β).symm)
  exact congrArg (fun v ↦ Y.map ((SegalGamma.proj m β, v) :
    (SegalGamma.mk m, F.op.obj k) ⟶ (SegalGamma.mk 1, F.op.obj k))) (F.op.map_id k)

/-- The first direction with the second index fixed. -/
def directionSecondSpectatorIso (q : SimplexCategory) (Y : GammaSpace.{w} 4) (m : ℕ)
    (k : MultiSimplex 3) : ((restrictIndices (insertSecond q) Y).level m).direction 0 k ≅
      (Y.level m).direction 0 ((insertSecond q).obj k) :=
  NatIso.ofComponents
    (fun b ↦ (Y.level m).mapIso (Pi.isoMk fun j ↦ eqToIso (by fin_cases j <;> rfl) :
      (directionFunctor 0 ((insertSecond q).obj k)).obj b.unop ≅
        (insertSecond q).obj ((directionFunctor 0 k).obj b.unop)).op)
    fun {b b'} f ↦ by
      change (Y.level m).map _ ≫ (Y.level m).map _ = (Y.level m).map _ ≫ (Y.level m).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (Y.level m).map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
      fin_cases j <;> rfl

/-- The second direction with the first index fixed. -/
def directionFirstSpectatorIso (a : SimplexCategory) (Y : GammaSpace.{w} 4) (m : ℕ)
    (k : MultiSimplex 3) : ((restrictIndices (insertFirst a) Y).level m).direction 0 k ≅
      (Y.level m).direction 1 ((insertFirst a).obj k) :=
  NatIso.ofComponents
    (fun b ↦ (Y.level m).mapIso (Pi.isoMk fun j ↦ eqToIso (by fin_cases j <;> rfl) :
      (directionFunctor 1 ((insertFirst a).obj k)).obj b.unop ≅
        (insertFirst a).obj ((directionFunctor 0 k).obj b.unop)).op)
    fun {b b'} f ↦ by
      change (Y.level m).map _ ≫ (Y.level m).map _ = (Y.level m).map _ ≫ (Y.level m).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (Y.level m).map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
      fin_cases j <;> rfl

namespace GridDiagram

variable {G : GridDiagram.{w}} (hG : G.IsSegalGrid)
  {X : GammaSpace.{w} 4} {η : G.stringSpace ⟶ X} (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η)
  (hfib : ∀ q, IsInjectivelyFibrant (restrictIndices (insertSecond q) X))
  (hcom : ∀ q, Nonempty (restrictIndices (insertSecond q) (GammaSpace.classify 2 X) ≅
    GammaSpace.classify 1 (restrictIndices (insertSecond q) X)))

/-- The comparison of strings with the second index fixed. -/
def restrictUnit (η : G.stringSpace ⟶ X) (q : SimplexCategory) :
    (G.atSecond q).stringSpace ⟶ restrictIndices (insertSecond q) X :=
  (G.stringSpaceSecondIso q).hom ≫ Functor.whiskerLeft (gammaIndex (insertSecond q)) η

include hη in
/-- The comparison with the second index fixed is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_restrictUnit (q : SimplexCategory) :
    IsLevelwiseWeakEquivalence (restrictUnit η q) :=
  fun j ↦ (IsWeakEquivalence.of_isIso ((G.stringSpaceSecondIso q).hom.app j)).comp (hη _)

include hG hX hη hfib hcom in
/-- The Segal maps of the classified strings of grids are weak equivalences. -/
theorem isWeakEquivalence_segalMap_classify (m : ℕ) (k : MultiSimplex 4) :
    IsWeakEquivalence ((GammaSpace.classify 2 X).segalMap m (op k)) := by
  obtain ⟨e⟩ := hcom (k 1)
  have ek : (insertSecond (k 1)).obj ![k 0, k 2, k 3] = k := funext fun j ↦ by fin_cases j <;> rfl
  have h := GammaSpace.isWeakEquivalence_segalMap_of_levelwise (F := e.inv)
    (fun _ ↦ IsWeakEquivalence.of_isIso _)
    (GammaSpace.kanComplex_classify_obj 1 fun n ↦
      (hG.isStringDiagram_atSecond (k 1)).isSegalAlong_level
      (hfib _) (isLevelwiseWeakEquivalence_restrictUnit hη _) n)
    (fun p ↦ kanComplex_classify hG.isStringDiagram_atSecond hX hη ((gammaIndex _).obj p))
    m (op ![k 0, k 2, k 3])
    (Universe.TensorMoritaDiagram.isWeakEquivalence_segalMap_classify
      (hG.isSegalDiagram_atSecond _) (hG.isStringDiagram_atSecond _) (hfib _)
      (isLevelwiseWeakEquivalence_restrictUnit hη _) m _)
  rw [segalMap_restrictIndices] at h
  exact ek ▸ h

include hG hX hη hfib hcom in
/-- Over one point the classified strings of grids are Segal spaces in the first direction. -/
theorem isSegalSpace_firstDirection_classify (k : MultiSimplex 4) :
    (((GammaSpace.classify 2 X).level 1).direction 0 k).IsSegalSpace := by
  obtain ⟨e⟩ := hcom (k 1)
  have ek : (insertSecond (k 1)).obj ![k 0, k 2, k 3] = k := funext fun j ↦ by fin_cases j <;> rfl
  have hs := Universe.TensorMoritaDiagram.isSegalSpace_classify_first
    (hG.isSegalDiagram_atSecond (k 1)) (hG.isStringDiagram_atSecond _) (hfib _)
    (isLevelwiseWeakEquivalence_restrictUnit hη _) ![k 0, k 2, k 3]
  have h₁ := hs.of_levelwise
    (isLevelwiseWeakEquivalence_direction
      (F := Universe.GammaSpace.levelClassifyMap 1 (restrictIndices (insertSecond (k 1)) X) 1 ≫
        ((Functor.curry.map e.inv).app (SegalGamma.mk 1) :
          (GammaSpace.classify 1 (restrictIndices (insertSecond (k 1)) X)).level 1 ⟶
            (restrictIndices (insertSecond (k 1)) (GammaSpace.classify 2 X)).level 1))
      (fun j ↦ (IsWeakEquivalence.id _).comp
        (IsWeakEquivalence.of_isIso (e.inv.app (SegalGamma.mk 1, j)))) 0 _)
    (fun _ ↦ kanComplex_classify hG.isStringDiagram_atSecond hX hη _)
  have h₂ := h₁.of_levelwise
    (F := (directionSecondSpectatorIso (k 1) (GammaSpace.classify 2 X) 1 _).hom)
    (fun _ ↦ IsWeakEquivalence.of_isIso _)
    (fun b ↦ kanComplex_level_classify hG.isStringDiagram_atSecond hX hη 1
      (op ((directionFunctor 0 ((insertSecond (k 1)).obj ![k 0, k 2, k 3])).obj b.unop)))
  exact ek ▸ h₂

variable (hfib₁ : ∀ a, IsInjectivelyFibrant (restrictIndices (insertFirst a) X))
  (hcom₁ : ∀ a, Nonempty (restrictIndices (insertFirst a) (GammaSpace.classify 2 X) ≅
    GammaSpace.classify 1 (restrictIndices (insertFirst a) X)))

/-- The comparison of strings with the first index fixed. -/
def restrictUnitFirst (η : G.stringSpace ⟶ X) (a : SimplexCategory) :
    (G.atFirst a).stringSpace ⟶ restrictIndices (insertFirst a) X :=
  (G.stringSpaceFirstIso a).hom ≫ Functor.whiskerLeft (gammaIndex (insertFirst a)) η

include hη in
/-- The comparison with the first index fixed is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_restrictUnitFirst (a : SimplexCategory) :
    IsLevelwiseWeakEquivalence (restrictUnitFirst η a) :=
  fun j ↦ (IsWeakEquivalence.of_isIso ((G.stringSpaceFirstIso a).hom.app j)).comp (hη _)

include hG hX hη hfib₁ hcom₁ in
/-- Over one point the classified strings of grids are Segal spaces in the second direction. -/
theorem isSegalSpace_secondDirection_classify (k : MultiSimplex 4) :
    (((GammaSpace.classify 2 X).level 1).direction 1 k).IsSegalSpace := by
  obtain ⟨e⟩ := hcom₁ (k 0)
  have ek : (insertFirst (k 0)).obj ![k 1, k 2, k 3] = k := funext fun j ↦ by fin_cases j <;> rfl
  have hs := Universe.TensorMoritaDiagram.isSegalSpace_classify_first
    (hG.isSegalDiagram_atFirst (k 0)) (hG.isStringDiagram_atFirst _) (hfib₁ _)
    (isLevelwiseWeakEquivalence_restrictUnitFirst hη _) ![k 1, k 2, k 3]
  have h₁ := hs.of_levelwise
    (isLevelwiseWeakEquivalence_direction
      (F := Universe.GammaSpace.levelClassifyMap 1 (restrictIndices (insertFirst (k 0)) X) 1 ≫
        ((Functor.curry.map e.inv).app (SegalGamma.mk 1) :
          (GammaSpace.classify 1 (restrictIndices (insertFirst (k 0)) X)).level 1 ⟶
            (restrictIndices (insertFirst (k 0)) (GammaSpace.classify 2 X)).level 1))
      (fun j ↦ (IsWeakEquivalence.id _).comp
        (IsWeakEquivalence.of_isIso (e.inv.app (SegalGamma.mk 1, j)))) 0 _)
    (fun _ ↦ kanComplex_classify hG.isStringDiagram_atSecond hX hη _)
  have h₂ := h₁.of_levelwise
    (F := (directionFirstSpectatorIso (k 0) (GammaSpace.classify 2 X) 1 _).hom)
    (fun _ ↦ IsWeakEquivalence.of_isIso _)
    (fun b ↦ kanComplex_level_classify hG.isStringDiagram_atSecond hX hη 1
      (op ((directionFunctor 1 ((insertFirst (k 0)).obj ![k 1, k 2, k 3])).obj b.unop)))
  exact ek ▸ h₂

end GridDiagram

end BraidedDualizability.BrTensModel
