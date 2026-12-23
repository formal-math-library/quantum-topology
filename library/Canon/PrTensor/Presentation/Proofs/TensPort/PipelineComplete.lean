import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.LevelOneComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomIso
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SegalMorphisms
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FirstDirectionComplete
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StageSpaces

/-!
# Completeness of an iterated classification

Classify a space in the second direction, replace, classify in the first and replace again. The
result is complete in all three directions when it is a 3-fold Segal space and the first space is
complete in the last direction: morphisms reduce completeness in the later directions to that of
the classifications and of the first space.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace

variable {A B W : MultiSimplicialSpace.{w} 3}
  (hA : IsInjectivelyFibrant A) (hB : IsInjectivelyFibrant B) (hW : IsInjectivelyFibrant W)
  (hA₁ : IsSegalAlong 1 A) (hB₀ : IsSegalAlong 0 B) (hN : W.IsNFoldSegalSpace)
  {η : classify 1 A ⟶ B} (hη : IsLevelwiseWeakEquivalence η)
  {θ : classify 0 B ⟶ W} (hθ : IsLevelwiseWeakEquivalence θ)

/-- A classification carries completeness of the morphisms of the classified space to the
morphisms between the images of its objects. -/
theorem isCompleteSegalSpace_direction_hom_map {V U : MultiSimplicialSpace.{w} 2}
    (hV : IsInjectivelyFibrant V) (hU : IsInjectivelyFibrant U) (hV₀ : IsSegalAlong 0 V)
    [∀ k, SSet.Quasicategory ((directionVertices 0 V).obj k)] {F : classify 0 V ⟶ U}
    (hF : IsLevelwiseWeakEquivalence F)
    (hd : ∀ a, (laterLine 0 (MultiSimplex.zero 1) V a).IsCompleteSegalSpace) (f g : V.Object) :
    ((Hom ((classifyObject 0 f).map F) ((classifyObject 0 g).map F)).direction 0
      (MultiSimplex.zero 1)).IsCompleteSegalSpace :=
  (isCompleteSegalSpace_direction_hom hV (hd _) (hd _) f g).of_levelwise
    (isLevelwiseWeakEquivalence_direction (F := homToClassify f g hV ≫ mapHom F _ _) (fun l ↦
      (isLevelwiseWeakEquivalence_homToClassify f g hV hV₀.isSegalSpace_slice l).comp
        (isLevelwiseWeakEquivalence_mapHom hF (kanComplex_classify hV₀) hU.kanComplex_obj
          (hasFibrantEnds_classify hV₀) (fun p ↦ fibration_source_target hU p.unop) _ _ l))
      0 _)
    fun _ ↦ (isInjectivelyFibrant_hom _ _ hU).kanComplex_obj _

include hB hB₀ hη hθ in
/-- The images of the objects of the first space meet every component. -/
theorem exists_object [∀ k, SSet.Quasicategory ((directionVertices 1 A).obj k)]
    [∀ k, SSet.Quasicategory ((directionVertices 0 B).obj k)] (z : W.Object) :
    ∃ x ∈ Set.range fun x : A.Object ↦ (classifyObject 0 ((classifyObject 1 x).map η)).map θ,
      SSet.π₀.mk x = SSet.π₀.mk z := by
  obtain ⟨_, ⟨y, rfl⟩, hz⟩ := exists_π₀_mk_classifyObject_map hθ z
  obtain ⟨y₀, hy⟩ := exists_π₀_mk_map hη y
  obtain ⟨x, rfl⟩ := exists_classifyObject y₀
  exact ⟨_, ⟨x, rfl⟩, (π₀_mk_map θ (π₀_mk_classifyObject_of_π₀ hB hB₀ hy)).trans hz⟩

include hB hW hA₁ hB₀ hN hη hθ in
/-- The iterated classification is complete in the second direction where the last index
vanishes. -/
theorem isCompleteSegalSpace_direction_one {k : MultiSimplex 3} (hk : k 2 = ⦋0⦌) :
    (W.direction 1 k).IsCompleteSegalSpace := by
  have hqA := quasicategory_directionVertices hA₁
  have h₂ : ∀ l : Fin 3, 1 < l → l = 2 := by decide
  exact isCompleteSegalSpace_direction_of_classify_first hB hB₀ hW hN hθ (j := (0 : Fin 2))
    (fun l hl ↦ (isCompleteSegalSpace_direction_classify_self hA₁ l fun i hi ↦
      hl i hi).of_levelwise
      (isLevelwiseWeakEquivalence_direction hη 1 l) fun _ ↦ hB.kanComplex_obj _)
    k fun l hl ↦ h₂ l hl ▸ hk

variable (hc : ∀ k, (A.direction 2 k).IsCompleteSegalSpace)
  (hE : HasFibrantEnds (classify 1 A))
  (hH : haveI := quasicategory_directionVertices hA₁
    ∀ x y : A.Object, ∃ F : classify 0 (Hom x y) ⟶ Hom (classifyObject 1 x) (classifyObject 1 y),
      IsLevelwiseWeakEquivalence F)

include hA hB hW hA₁ hB₀ hN hη hθ hc hE hH in
/-- The iterated classification is complete in the last direction. -/
theorem isCompleteSegalSpace_direction_two (k : MultiSimplex 3) :
    (W.direction 2 k).IsCompleteSegalSpace := by
  have hqA := quasicategory_directionVertices hA₁
  have hqB := quasicategory_directionVertices hB₀
  refine isCompleteSegalSpace_direction_of_segal hN.toIsNUpleSegalSpace hW (j := 0) (by decide) k
    fun a ha ↦ ?_
  interval_cases a
  · exact isCompleteSegalSpace_direction_of_zero hN (j := 0) (by decide) _
      (Function.update_self ..)
  refine isCompleteSegalSpace_direction_of_segal hN.toIsNUpleSegalSpace hW (j := 1) (by decide) _
    fun a ha ↦ ?_
  interval_cases a
  · exact isCompleteSegalSpace_direction_of_zero hN (j := 1) (by decide) _
      (Function.update_self ..)
  rw [direction_congr W 2 (k' := (MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))) fun l hl ↦ by
    fin_cases l
    · exact (Function.update_of_ne (by decide) ..).trans (Function.update_self ..)
    · exact Function.update_self ..
    · exact absurd rfl hl]
  refine isCompleteSegalSpace_direction_of_hom (j := (1 : Fin 2))
    (k := (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)) hW
    (isCompleteSegalSpace_direction_of_zero hN (j := 0) (by decide) _ rfl) (hN.isSegal _ _)
    (Set.range fun x : A.Object ↦ (classifyObject 0 ((classifyObject 1 x).map η)).map θ)
    (exists_π₀_mk_objectPoint
      (isWeakEquivalence_map_toZero hN ((directionFunctor_obj_of_ne (by decide) _).trans rfl))
      (exists_object hB hB₀ hη hθ)) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨G, hG⟩ := exists_homComparison hB hB₀ hW hθ ((classifyObject 1 x).map η)
    ((classifyObject 1 y).map η)
  obtain ⟨H, hH'⟩ := hH x y
  -- morphisms are the classification of those of the first space
  let V := Hom x y
  let U := Hom ((classifyObject 0 ((classifyObject 1 x).map η)).map θ)
    ((classifyObject 0 ((classifyObject 1 y).map η)).map θ)
  let F : classify 0 V ⟶ U := H ≫ mapHom η _ _ ≫ G
  have hF : IsLevelwiseWeakEquivalence F := fun l ↦ (hH' l).comp
    ((isLevelwiseWeakEquivalence_mapHom hη (kanComplex_classify hA₁) hB.kanComplex_obj hE
      (fun p ↦ fibration_source_target hB p.unop) _ _ l).comp (hG l))
  have hV : IsInjectivelyFibrant V := isInjectivelyFibrant_hom x y hA
  have hU : IsInjectivelyFibrant U := isInjectivelyFibrant_hom _ _ hW
  have hV₀ : IsSegalAlong 0 V := isSegalAlong_hom (j := (0 : Fin 2)) hA hA₁ x y
  have hqV := quasicategory_directionVertices hV₀
  refine isCompleteSegalSpace_direction_of_hom (j := (0 : Fin 1)) (k := MultiSimplex.zero 1) hU
    (isCompleteSegalSpace_direction_hom hW
      (isCompleteSegalSpace_direction_of_zero hN (j := 0) (by decide) _ rfl)
      (isCompleteSegalSpace_direction_of_zero hN (j := 1) (by decide) _ rfl) _ _)
    (isSegalSpace_direction_hom hW (hN.isSegal _ _) (hN.isSegal _ _) _ _)
    (Set.range fun f : V.Object ↦ (classifyObject 0 f).map F)
    (exists_π₀_mk_objectPoint (isWeakEquivalence_map_toZero_of_eq_zero U fun l ↦ ?_) fun z ↦ ?_) ?_
  · fin_cases l
    · exact (directionFunctor_obj_of_ne (by decide) _).trans rfl
    · exact directionFunctor_obj_self _
  · obtain ⟨z₀, hz⟩ := exists_π₀_mk_map hF z
    obtain ⟨f, rfl⟩ := exists_classifyObject z₀
    exact ⟨_, ⟨f, rfl⟩, hz⟩
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  have hd : ∀ a, (laterLine 0 (MultiSimplex.zero 1) V a).IsCompleteSegalSpace := fun a ↦
    isCompleteSegalSpace_direction_hom (j := (1 : Fin 2))
      (k := (MultiSimplex.cons 1).obj (a, MultiSimplex.zero 1)) hA (hc _) (hc _) x y
  exact isCompleteSegalSpace_direction_hom_map hV hU hV₀ hF hd f g

include hA hB hW hA₁ hB₀ hN hη hθ hc hE hH in
/-- The iterated classification is a complete 3-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_classifications : W.IsCompleteNFoldSegalSpace where
  toIsNFoldSegalSpace := hN
  isComplete i k h := by
    fin_cases i
    · exact (isCompleteSegalSpace_direction_classify_self hB₀ k h).of_levelwise
        (isLevelwiseWeakEquivalence_direction hθ 0 k) fun _ ↦ hW.kanComplex_obj _
    · exact isCompleteSegalSpace_direction_one hB hW hA₁ hB₀ hN hη hθ (h 2 (by decide))
    · exact isCompleteSegalSpace_direction_two hA hB hW hA₁ hB₀ hN hη hθ hc hE hH k

end BraidedDualizability.BrTensModel.Universe.MultiSimplicialSpace

namespace BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram

open Canon

open MultiSimplicialSpace

variable (P : TensorMoritaDiagram.{w})

/-- The replaced strings are complete in the last direction. -/
theorem isCompleteSegalSpace_direction_replacedStrings (m : ℕ) (k : MultiSimplex 3) :
    ((P.replacedStrings.level m).direction 2 k).IsCompleteSegalSpace :=
  (P.isCompleteSegalSpace_direction m k).of_levelwise
    (isLevelwiseWeakEquivalence_direction
      (F := ((Functor.curry.map (InjectiveReplacement.unit P.stringSpace)).app (SegalGamma.mk m) :
        P.stringSpace.level m ⟶ P.replacedStrings.level m))
      (fun j ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace
        (SegalGamma.mk m, j)) 2 k)
    fun _ ↦ (P.isInjectivelyFibrant_replacedStrings.gammaLevel (SegalGamma.mk m)).kanComplex_obj _

variable {P}

/-- Over one point the space of a diagram of strings is complete in every direction when it is a
3-fold Segal space there. -/
theorem IsSegalDiagram.isCompleteNFoldSegalSpace_moritaSpace (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (h₃ : ∀ m, IsSegalAlong 0 (P.replacedColumns.level m))
    (hN : (P.moritaSpace.level 1).IsNFoldSegalSpace) :
    (P.moritaSpace.level 1).IsCompleteNFoldSegalSpace := by
  have hA : IsInjectivelyFibrant (P.replacedStrings.level 1) :=
    P.isInjectivelyFibrant_replacedStrings.gammaLevel (SegalGamma.mk 1)
  have hA₁ := h.isSegalAlong_replacedStrings 1
  refine isCompleteNFoldSegalSpace_classifications hA
    (h.isInjectivelyFibrant_replacedColumns.gammaLevel _)
    ((InjectiveReplacement.isInjectivelyFibrant
      (GammaSpace.kanComplex_classify_obj 0 h₃)).gammaLevel _)
    hA₁ (h₃ 1) hN P.isLevelwiseWeakEquivalence_toReplacedColumns
    P.isLevelwiseWeakEquivalence_toMoritaSpace (P.isCompleteSegalSpace_direction_replacedStrings 1)
    (hs.hasFibrantEnds_classify_replacedStrings h) fun x y ↦ ?_
  have hqA := quasicategory_directionVertices hA₁
  have hqH := quasicategory_directionVertices (isSegalAlong_hom hA (j := (0 : Fin 2)) hA₁ x y)
  have := isIso_classifyHomSecond x y (preimage_core_secondVertices_le hA hA₁ x y)
  exact ⟨classifyHomSecond x y, fun k ↦ IsWeakEquivalence.of_isIso _⟩

/-- The space of a diagram of strings is complete when it is a symmetric monoidal 3-fold Segal
space. -/
theorem IsSegalDiagram.isSymmetricMonoidalComplete_moritaSpace (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (h₃ : ∀ m, IsSegalAlong 0 (P.replacedColumns.level m))
    (hN : P.moritaSpace.IsSymmetricMonoidalNFoldSegalSpace) :
    P.moritaSpace.IsSymmetricMonoidalCompleteNFoldSegalSpace :=
  (GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.isComplete_of_one hN)
    (InjectiveReplacement.isInjectivelyFibrant (GammaSpace.kanComplex_classify_obj 0 h₃))
    (hs.isCompleteNFoldSegalSpace_moritaSpace h h₃ (hN.isNFold 1))

end BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram
