import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Assembly
import Canon.StableMappingClass.PositiveBoundary.Proofs.PositiveLevels

/-!
# The positive boundary subcategory at the stages

The long manifolds with positive chains of cuts in one euclidean space are the union of the smooth
families with positive chains of the stages, and squashing the parameters shows that they are as
good as all long manifolds with positive chains.  So the classifying map of the positive boundary subcategory is a weak
homotopy equivalence when forgetting the chains gives one from the union of the latter to the long
manifolds of the stages.

## Main definitions

* `StableMappingClass.PositiveBoundary.positiveSeq θ`,
  `StableMappingClass.PositiveBoundary.positiveToLongSeq θ`

## Main results

* `StableMappingClass.PositiveBoundary.isWeakEquivalence_positiveClassifyingMap_of_colimit`
-/

open CategoryTheory Limits Opposite Simplicial Set Bundle HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.LongManifold
  CobordismProgram.Bisimplicial CobordismProgram.Smoothing CobordismProgram.Stages

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The smooth families with positive chains of cuts of a stage, on the diagonal. -/
abbrev positiveStage (q : ℕ) : SSet.{0} :=
  diag.obj (positiveSmoothCuts (kind θ (q + 1)) d).toSpace

/-- Adding a last coordinate keeps positive chains positive. -/
theorem stabiliseCuts_mem {q : ℕ} {P L : SimplexCategoryᵒᵖ}
    (v : ((smoothCuts (kind θ (q + 1)) d).obj P).obj L)
    (hv : v ∈ ((positiveSmoothCuts (kind θ (q + 1)) d).obj P).obj L) :
    ((stabiliseCuts θ q).app P).app L v ∈
      ((positiveSmoothCuts (kind θ (q + 1 + 1)) d).obj P).obj L := by
  rw [mem_positiveLongCuts_graphCuts_iff] at hv ⊢
  have e : ((graphCuts θ (q + 1)).app P).app L (((stabiliseCuts θ q).app P).app L v) =
      ((graphCuts θ q).app P).app L v :=
    Subtype.ext <| LongCuts.ext (by exact rfl)
      (by exact valueGraph_stabilise fun s ↦ (v.1 s).2)
  exact (congrArg (· ∈ ((positiveBoundedCuts θ).obj P).obj L) e).mpr hv

/-- Adding a last coordinate to the families with positive chains. -/
def positiveStep (q : ℕ) : positiveStage θ q ⟶ positiveStage θ (q + 1) where
  app L := ↾fun v => ⟨((stabiliseCuts θ q).app L).app L v.1, stabiliseCuts_mem θ v.1 v.2⟩
  naturality _ _ f := by
    ext v
    exact Subtype.ext (NatTrans.naturality_apply (diag.map (stabiliseCuts θ q)) f v.1 :)

/-- The families with positive chains along stabilisation. -/
def positiveSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (positiveStep θ)

/-- Including them in all families with chains. -/
def positiveToCutsSeq : positiveSeq θ ⟶ cutsSeq θ :=
  NatTrans.ofSequence (fun q ↦ diag.map (positiveSmoothCuts (kind θ (q + 1)) d).ι) fun q ↦
    (congrArg (· ≫ diag.map (positiveSmoothCuts (kind θ (q + 1 + 1)) d).ι)
      (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((by rfl : positiveStep θ q ≫ diag.map (positiveSmoothCuts (kind θ (q + 1 + 1)) d).ι =
          diag.map (positiveSmoothCuts (kind θ (q + 1)) d).ι ≫ cutsStep θ q).trans
        (congrArg (_ ≫ ·) (Functor.ofSequence_map_homOfLE_succ (cutsStep θ) q).symm))

/-- Forgetting the chains at all stages. -/
def positiveToLongSeq : positiveSeq θ ⟶ longSeq θ :=
  positiveToCutsSeq θ ≫ cutsToLongSeq θ

/-- The graphs of the families with positive chains. -/
def positiveStageIncl (q : ℕ) : positiveStage θ q ⟶ diag.obj (positiveBoundedCuts θ).toSpace where
  app L := ↾fun v => ⟨(stageIncl θ q).app L v.1, (mem_positiveLongCuts_graphCuts_iff v.1).1 v.2⟩
  naturality _ _ f := by
    ext v
    exact Subtype.ext (NatTrans.naturality_apply (stageIncl θ q) f v.1 :)

/-- The nerve of the positive boundary subcategory is the positive chains of the nerve. -/
def nerveToChains :
    positiveNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⟶
      (positiveChains θ).toSpace where
  app _ :=
    { app := fun _ => ↾fun x => ⟨x ⋙ wideSubcategoryInclusion _, fun h => (x.map h).property⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- It is an isomorphism. -/
theorem isIso_nerveToChains : IsIso (nerveToChains θ) := by
  have : ∀ P, IsIso ((nerveToChains θ).app P) := fun P => by
    have : ∀ L, IsIso (((nerveToChains θ).app P).app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun x y h => functor_ext_wide (congrArg Subtype.val h :),
        fun x => ⟨{ obj := fun i => ⟨x.1.obj i⟩
                    map := fun g => ⟨x.1.map g, x.2 g⟩
                    map_id := fun i => WideSubcategory.hom_ext _ (x.1.map_id i)
                    map_comp := fun g g' => WideSubcategory.hom_ext _ (x.1.map_comp g g') },
          Subtype.ext rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The positive long manifolds with cuts are as good as all when the families with positive
chains of the stages are. -/
theorem isWeakEquivalence_diag_positiveLongCuts
    (h₁ : HigherCat.IsWeakEquivalence (colimMap (positiveToCutsSeq θ))) :
    HigherCat.IsWeakEquivalence (diag.map (positiveLongCuts θ).ι) := by
  refine ((positiveLongCuts θ).isWeakEquivalence_diag_ι_iff (isComponentUnion_positiveLongCuts θ)
    _ (isWeakEquivalence_boundedInclusion _ _ d)).2 ?_
  -- both sides are unions of their stages
  let c : Cocone (cutsSeq θ) :=
    { pt := _
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj _) (stageIncl θ) fun q ↦
        (congrArg (· ≫ stageIncl θ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
          ((cutsStep_stageIncl θ q).trans (Category.comp_id _).symm) }
  have hc : IsColimit c :=
    isColimitOfUnion c (stageIncl_injective θ) (exists_stageIncl_eq θ)
  let c' : Cocone (positiveSeq θ) :=
    { pt := _
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj _) (positiveStageIncl θ) fun q ↦
        (congrArg (· ≫ positiveStageIncl θ (q + 1))
          (Functor.ofSequence_map_homOfLE_succ _ q)).trans ((by
            ext L v
            exact Subtype.ext (congrArg (fun k => k.app L v.1) (cutsStep_stageIncl θ q) :) :
            positiveStep θ q ≫ positiveStageIncl θ (q + 1) = positiveStageIncl θ q).trans
              (Category.comp_id _).symm) }
  have hc' : IsColimit c' := by
    refine isColimitOfUnion c' (fun q L v v' hvv' => Subtype.ext
      (stageIncl_injective θ q L (congrArg Subtype.val hvv' :))) fun L x => ?_
    obtain ⟨q, y, hy⟩ := exists_stageIncl_eq θ L x.1
    exact ⟨q, ⟨y, (mem_positiveLongCuts_graphCuts_iff y).2
      ((congrArg (· ∈ ((positiveBoundedCuts θ).obj L).obj L) hy).mpr x.2)⟩, Subtype.ext hy⟩
  have hiso : ∀ {F : ℕ ⥤ SSet.{0}} {c : Cocone F} (hc : IsColimit c),
      HigherCat.IsWeakEquivalence ((colimit.isColimit F).desc c) := fun {F} c hc =>
    CobordismProgram.isWeakEquivalence_of_isColimit (𝟙 F)
      (fun _ ↦ HigherCat.isWeakEquivalence_id _) (colimit.isColimit _) hc _ fun q ↦
        ((colimit.isColimit F).fac c q).trans (Category.id_comp _).symm
  have e : (colimit.isColimit _).desc c' ≫ diag.map (positiveBoundedCuts θ).ι =
      colimMap (positiveToCutsSeq θ) ≫ (colimit.isColimit _).desc c :=
    colimit.hom_ext fun q => by
      rw [colimit.isColimit_desc, colimit.isColimit_desc, colimit.ι_desc_assoc, ι_colimMap_assoc,
        colimit.ι_desc]
      rfl
  exact (hiso hc').of_comp_left (e.symm ▸ h₁.comp (hiso hc))

/-- **Reduction to the stages.**  If forgetting the positive chains gives a weak homotopy
equivalence of the colimits, the positive boundary subcategory has the classifying space of the
cobordism category. -/
theorem isWeakEquivalence_positiveClassifyingMap_of_colimit
    (h : HigherCat.IsWeakEquivalence (colimMap (positiveToLongSeq θ))) :
    HigherCat.IsWeakEquivalence
      (positiveClassifyingMap (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) := by
  have h₁ : HigherCat.IsWeakEquivalence (colimMap (positiveToCutsSeq θ)) := by
    refine (isWeakEquivalence_colimMap_cutsToLongSeq θ).of_comp_right ?_
    have e : colimMap (positiveToCutsSeq θ) ≫ colimMap (cutsToLongSeq θ) =
        colimMap (positiveToLongSeq θ) :=
      colimit.hom_ext fun q => by simp [positiveToLongSeq]
    exact e.symm ▸ h
  have h₂ := isWeakEquivalence_diag_positiveLongCuts θ h₁
  -- back along straightening and cutting
  have h₃ := ((positiveLongCuts θ).isWeakEquivalence_diag_ι_iff
    (isComponentUnion_positiveLongCuts θ) _ (isWeakEquivalence_straightInclusion _ _ d)).1 h₂
  have e₁ : (positiveLongCuts θ).preimage (straightInclusion _ _ d) =
      (positiveChains θ).preimage (cutNerve _ _ d) :=
    LevelSub.ext' fun P L A => mem_positiveStraightCuts_iff A
  rw [e₁] at h₃
  have h₄ := ((positiveChains θ).isWeakEquivalence_diag_ι_iff isComponentUnion_positiveChains _
    (isWeakEquivalence_cutNerve _ _ d)).2 h₃
  have := isIso_nerveToChains θ
  exact (HigherCat.isWeakEquivalence_of_isIso (diag.map (nerveToChains θ))).comp h₄

end StableMappingClass.PositiveBoundary
