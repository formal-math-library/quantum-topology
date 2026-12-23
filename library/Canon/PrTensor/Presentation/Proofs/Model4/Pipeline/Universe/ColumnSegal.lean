import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.OtherDirections
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.ColumnTower
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StageSpaces

/-!
# The classification of strings along their lengths

In an injectively fibrant diagram receiving a levelwise weak equivalence from the spaces of strings
of a Segal diagram, the classification along the lengths of strings is, over one point, a Segal
space in the first direction, and its Segal maps over finite pointed sets are weak equivalences.
-/

universe w

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace MultiSimplicialSpace

open Canon.MultiSimplicialSpace

/-- The objects along a direction as the image of the equivalences at an index between which and
the index vanishing above the direction there are maps. -/
theorem directionObjects_eq_image {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{w} n)
    {k k' : MultiSimplex n} (u : k ⟶ k') (v : k' ⟶ zeroAbove i k) (w : zeroAbove i k ⟶ k')
    (hv : u ≫ v = toZeroAbove i k) (hw : toZeroAbove i k ≫ w = u) :
    directionObjects i X (op k) =
      (SSet.core _).image ((directionVertices i X).map u.op) := by
  refine le_antisymm ?_ ?_ <;> rintro l _ ⟨x, hx, rfl⟩
  · refine ⟨((directionVertices i X).map v.op).app l x, SSet.core_le_preimage _ l hx, ?_⟩
    rw [← hv, op_comp, Functor.map_comp]
    rfl
  · refine ⟨((directionVertices i X).map w.op).app l x, SSet.core_le_preimage _ l hx, ?_⟩
    rw [← hw, op_comp, Functor.map_comp]
    rfl

/-- Indices which agree away from a direction have isomorphic classifications along it. -/
theorem isIso_classifyFamily_map_agreeMap {n : ℕ} {i : Fin n} (X : MultiSimplicialSpace.{w} n)
    {a b : MultiSimplex n} (h : ∀ l, l ≠ i → a l = b l) :
    IsIso ((classifyFamily i X).map (agreeMap h).op) := by
  let h' : ∀ l, l ≠ i → b l = a l := fun l hl ↦ (h l hl).symm
  refine ⟨(classifyFamily i X).map (agreeMap h').op, ?_, ?_⟩ <;>
  · rw [← Functor.map_comp, ← op_comp]
    refine (classifyFamily_map_congr _ (𝟙 _) fun l hl ↦ ?_).trans
      ((classifyFamily i X).map_id _)
    show agreeMap _ l ≫ agreeMap _ l = 𝟙 _
    rw [agreeMap, agreeMap, dif_neg hl, dif_neg hl, eqToHom_trans]
    rfl

end MultiSimplicialSpace

namespace TensorMoritaDiagram

open MultiSimplicialSpace
open SimplicialSpace (levelVertices levelVerticesMap)

/-- The indices of strings of length zero as the first simplicial index varies. -/
def firstFamily (c : SimplexCategory) : SimplexCategory ⥤ MultiSimplex 3 where
  obj b := ![b, ⦋0⦌, c]
  map f := Fin.cases f (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i ↦ i.elim0))
  map_id _ := funext fun l ↦ by fin_cases l <;> rfl
  map_comp _ _ := funext fun l ↦ by
    fin_cases l
    · rfl
    · exact (Category.id_comp (obj := SimplexCategory) _).symm
    · exact (Category.id_comp (obj := SimplexCategory) _).symm

variable {P : TensorMoritaDiagram.{w}} {X : GammaSpace.{w} 3} {η : P.stringSpace ⟶ X}

/-- Over one point the vertices along strings as the first index varies are those at strings of
length zero. -/
noncomputable def firstFamilyIso (k : MultiSimplex 3) :
    (firstFamily (k 2)).op ⋙ directionVertices 1 (X.levels.obj (SegalGamma.mk 1)) ≅
      vertexFamily 1 0 (X.levels.obj (SegalGamma.mk 1)) k :=
  agreeIso _
    (fun b l hl ↦ by
      rw [directionFunctor_obj]
      fin_cases l
      · exact Function.update_self ..
      · exact absurd rfl hl
      · exact Function.update_of_ne (by decide) ..)
    fun {b b'} f l hl ↦ by
      fin_cases l
      · erw [directionFunctor_map_self]
        simp only [Category.assoc]
        erw [eqToHom_trans]
        rfl
      · exact absurd rfl hl
      · erw [directionFunctor_map_of_ne (by decide)]
        erw [eqToHom_trans, Category.comp_id]

variable (hs : P.IsSegalDiagram) (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η)

include hs h hX hη

/-- Over one point gluing in the first direction is a trivial fibration on the vertices along
strings. -/
theorem rlp_spineMap_vertexFamily_first (k : MultiSimplex 3) (a : ℕ) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp
      (SimplicialSpace.spineMap (vertexFamily 1 0 (X.levels.obj (SegalGamma.mk 1)) k) a 1) := by
  refine SimplicialSpace.rlp_spineMap_of_iso (firstFamilyIso k) ?_
  have hF : IsInjectiveFibration (GammaSpace.restrictionComparison 1 X
      (frontIndex_lastIndex (k 2) a)) :=
    GammaSpace.isInjectiveFibration_restriction hX _ (cutsOut_glue (k 2) a)
  have hd := fun a ↦ isDiscretelyFibrant_cell a (k 2) hX 1
  have hq := SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_lastIndex (c := k 2) hX a)
  have hq' := hq.of_isPullback (IsPullback.of_hasPullback
    ((X.directionFamily 1).map (lastIndex a (k 2))) ((X.directionFamily 1).map (firstIndex (k 2))))
  have hV := SimplicialSpace.rlp_levelVerticesMap
    (.of_isInjectiveFibration hF) (hd _) (hq'.isDiscretelyFibrant (hd _))
    (isSegalSpace_cell h hX hη 1 (a + 1) (k 2))
    (SimplicialSpace.IsSegalSpace.of_isPullback (IsPullback.of_hasPullback
      ((X.directionFamily 1).map (lastIndex a (k 2))) ((X.directionFamily 1).map
          (firstIndex (k 2))))
      hq (hd _) (hd _) (hd _) (isSegalSpace_cell h hX hη 1 _ _) (isSegalSpace_cell h hX hη 1 _ _)
      (isSegalSpace_cell h hX hη 1 _ _))
    (surjective_restrictionComparison_glue hs h hX hη a)
    (rlp_relativeRestriction_glue hs h hX hη a)
  let E := (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{w} (Type w)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌))
  let W := (firstFamily (k 2)).op ⋙ directionVertices 1 (X.levels.obj (SegalGamma.mk 1))
  let D := X.directionFamily 1
  have e : ∀ {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌),
      E.map (D.map (indexMap (𝟙 (SegalGamma.mk 1)) f (k 2))) = W.map f.op := fun f ↦
    congrArg levelVerticesMap (GammaSpace.directionFamily_map_id _ _ _)
  exact (rlp_map_lift_iff E _ (e _) (e _) (e _) (e _) _).1 hV

/-- Over one point the ends of edges of the first direction give Kan fibrations of cores. -/
theorem fibration_coreMap_vertexFamily_first (k : MultiSimplex 3) (hk : k 2 = ⦋0⦌) (e : Fin 2) :
    Fibration (SSet.coreMap ((vertexFamily 1 0 (X.levels.obj (SegalGamma.mk 1)) k).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)) := by
  let η' := firstFamilyIso (X := X) k
  rw [← NatIso.naturality_1 η' (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op, SSet.coreMap_comp,
    SSet.coreMap_comp]
  have := isIso_coreMap (η'.inv.app (op ⦋1⦌))
  have := isIso_coreMap (η'.hom.app (op ⦋0⦌))
  suffices Fibration (SSet.coreMap (((firstFamily (k 2)).op ⋙
      directionVertices 1 (X.levels.obj (SegalGamma.mk 1))).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)) by
    infer_instance
  rw [hk]
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ e = SimplexCategory.δ j :=
    ⟨e.rev, by fin_cases e <;> decide⟩
  rw [hj]
  have hd := fun a ↦ isDiscretelyFibrant_cell a ⦋0⦌ hX 1
  have sd := fun a ↦ isSegalSpace_cell h hX hη 1 a ⦋0⦌
  have := (hd 1).quasicategory_levelVertices (sd 1)
  have := (hd 0).quasicategory_levelVertices (sd 0)
  have hq := SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (GammaSpace.isInjectiveFibration_map hX _
      (injective_restrictIndex_indexMap ⦋0⦌ (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ j)))
  have := hq.innerFibration_levelVerticesMap (hd 1) (hd 0) (sd 1) (sd 0)
  have hf := SSet.fibration_coreMap ((hd 0).hasEquivalenceHornFillers_levelVertices (sd 0))
    (hq.hasEquivalenceHornLifts_levelVerticesMap (hd 1) (hd 0) (sd 1) (sd 0))
    (hasLiftingProperty_invertibleArrowsOver_ends hs h hX hη j)
  have e : levelVerticesMap ((X.directionFamily 1).map
      (indexMap (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ j) ⦋0⦌)) =
        ((firstFamily ⦋0⦌).op ⋙ directionVertices 1 (X.levels.obj (SegalGamma.mk 1))).map
          (SimplexCategory.δ j).op :=
    congrArg levelVerticesMap (GammaSpace.directionFamily_map_id _ _ _)
  rw [e] at hf
  exact hf

/-- Over one point the classification of strings is a Segal space in the first direction. -/
theorem isSegalSpace_classify_first (k : MultiSimplex 3) :
    ((MultiSimplicialSpace.classify 1 (X.levels.obj (SegalGamma.mk 1))).direction 0
      k).IsSegalSpace :=
  GammaSpace.isSegalSpace_classify_of_lt hX (h.isSegalAlong_level hX hη 1) k (by decide)
    (rlp_spineMap_vertexFamily_first hs h hX hη)
    fun k' hk' ↦ fibration_coreMap_vertexFamily_first hs h hX hη k' (hk' 2 (by decide))

/-- The Segal maps of the classification of strings are weak equivalences. -/
theorem isWeakEquivalence_segalMap_classify (m : ℕ) (k : (MultiSimplex 3)ᵒᵖ) :
    IsWeakEquivalence ((GammaSpace.classify 1 X).segalMap m k) := by
  obtain ⟨k⟩ := k
  let a := (k 0).len
  let c := k 2
  let k₀ : MultiSimplex 3 := ![⦋a⦌, ⦋0⦌, c]
  let b := op (k 1)
  let F := fun γ ↦ classifyFamily 1 (X.levels.obj γ)
  let G := fun β : Fin m ↦
    classifyFamilyMap 1 (X.levels.map (SegalGamma.proj m β))
  have hk₀ : ∀ l, l ≠ (1 : Fin 3) → k₀ l = k l := fun l hl ↦ by
    fin_cases l
    exacts [rfl, absurd rfl hl, rfl]
  let θ := fun γ ↦ ((F γ).map (agreeMap hk₀).op).app b
  have hθ : ∀ γ, IsIso (θ γ) := fun γ ↦
    haveI := isIso_classifyFamily_map_agreeMap (X.levels.obj γ) hk₀
    inferInstance
  have e : (GammaSpace.classify 1 X).segalMap m (op k) =
      Pi.lift fun β ↦ ((G β).app (op k)).app b := by
    refine Pi.hom_ext _ _ fun β ↦ (Pi.lift_π _ β).trans (Eq.trans ?_ (Pi.lift_π _ β).symm)
    let C := X.levels ⋙ MultiSimplicialSpace.classifyFunctor 1
    change (C.map (SegalGamma.proj m β)).app (op k) ≫ (C.obj (SegalGamma.mk 1)).map (𝟙 (op k)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [e]
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (Limits.Pi.map fun _ : Fin m ↦ θ (SegalGamma.mk 1)))).1 ?_
  have nat : (Pi.lift fun β ↦ ((G β).app (op k)).app b) ≫
      Limits.Pi.map (fun _ : Fin m ↦ θ (SegalGamma.mk 1)) =
        θ (SegalGamma.mk m) ≫ Pi.lift fun β ↦ ((G β).app (op k₀)).app b := by
    refine Pi.hom_ext _ _ fun β ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Category.assoc, Pi.lift_π,
      ← NatTrans.comp_app, ← NatTrans.comp_app]
    exact congrArg (NatTrans.app · b) ((G β).naturality (agreeMap hk₀).op).symm
  refine (congrArg IsWeakEquivalence nat).mpr ?_
  refine (IsWeakEquivalence.of_isIso (θ (SegalGamma.mk m))).comp ?_
  have hz : zeroAbove 1 k₀ = ![⦋a⦌, ⦋0⦌, ⦋0⦌] := funext fun l ↦ by fin_cases l <;> rfl
  have hu : toZeroAbove 1 k₀ = collapseChains a c ≫ eqToHom hz.symm := funext fun l ↦ by
    show toZeroAbove 1 k₀ l = collapseChains a c l ≫ (eqToHom hz.symm) l
    rw [Functor.eqToHom_proj]
    fin_cases l
    · exact (Category.id_comp (obj := SimplexCategory) _).symm
    · exact (Category.id_comp (obj := SimplexCategory) _).symm
    · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  have hT : ∀ m, directionObjects 1 (X.levels.obj (SegalGamma.mk m)) (op k₀) =
      cellObjects a c X m := fun m ↦ by
    refine (directionObjects_eq_image 1 _ (collapseChains a c) (eqToHom hz.symm) (eqToHom hz)
      hu.symm (by rw [hu, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])).trans ?_
    exact congrArg (fun φ ↦ (SSet.core _).image φ)
      (congrArg levelVerticesMap (GammaSpace.directionFamily_map_id _ _ _)).symm
  have hg : ∀ β : Fin m, (directionVerticesMap 1 (X.levels.map (SegalGamma.proj m β))).app (op k₀) =
      levelVerticesMap ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj m β) a c)) :=
    fun β ↦ congrArg levelVerticesMap (NatTrans.ext (funext fun d ↦ by
      rw [GammaSpace.directionFamily_map_app]
      refine congrArg X.map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun l ↦ ?_)))
      have : firstIndexMap (𝟙 ⦋a⦌) c = 𝟙 k₀ := funext fun l ↦ by fin_cases l <;> rfl
      show _ = ((directionFunctors 1).map (firstIndexMap (𝟙 ⦋a⦌) c)).app d.unop l
      rw [this, CategoryTheory.Functor.map_id]
      rfl))
  have key : ∀ (Tm : (cellVertices a c X m).Subcomplex) (T₁ : (cellVertices a c X 1).Subcomplex)
      (φ : Fin m → (cellVertices a c X m ⟶ cellVertices a c X 1))
      (hle : ∀ β, Tm ≤ T₁.preimage (φ β)), Tm = cellObjects a c X m → T₁ = cellObjects a c X 1 →
      (∀ β, φ β =
        levelVerticesMap ((X.directionFamily 1).map (pointsIndex (SegalGamma.proj m β) a c))) →
      IsWeakEquivalence (Pi.lift fun β ↦ (pinnedDiagramMap (φ β) (hle β)).app b) := by
    rintro _ _ φ hle rfl rfl hφ
    refine (congrArg IsWeakEquivalence (congrArg Pi.lift (funext fun β ↦ ?_))).mp
      (isWeakEquivalence_pinned_points a c hs h hX hη m b)
    exact congrArg (NatTrans.app · b) (pinnedDiagramMap_congr (hφ β).symm _ _)
  exact key _ _ _ (fun β ↦ directionObjects_le_preimage_map 1 _ (op k₀)) (hT m) (hT 1) hg

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
