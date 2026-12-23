import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.TangleGeneral.Descent.Proofs.Family
import Canon.TangleGeneral.Glued.Proofs.SectionsPullback

/-!
# Theories with labels in a space as sections

A theory on the tangles labelled by the paths ending on a space over the planes restricts, along
each singular simplex of the space, to a theory over the simplex.  So it gives a section, over
the singular simplices of the space, of the pullback of the theories over the simplices of planes.

## Main definitions

* `TangleGeneral.Descent.theories c π`: theories on the labelled tangles, with strict base.
* `TangleGeneral.Descent.valueSpace c π`: the pullback of the theories over simplices of planes.
* `TangleGeneral.Descent.reading c π`: the section of a theory.

## Main results

* `TangleGeneral.Descent.reading_naturality`: it is natural in the space over the planes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (sectionSpace sectionSpaceι idPoint)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (π : C(X, Planes r e n)) {π' : C(Y, Planes r e n)}

/-- The singular simplices of a space. -/
abbrev singularSpace (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The planes of singular simplices. -/
abbrev singPlanes : singularSpace X ⟶ planeSimplices r e n :=
  TopCat.toSSet.map (TopCat.ofHom π)

/-- The theories on tangles labelled by the paths ending on the space, equal to `c` on the empty
tangles. -/
abbrev theories : SSet.{0} :=
  pullback (mapSpace.precomp (emptyLabelled (pathStart π)) Z)
    (SSet.const (X := Δ[0]) (mapSpace.ofHom c))

/-- The map of a theory. -/
abbrev theoriesι : theories c π ⟶ mapSpace (Labelled (pathStart π)) Z :=
  pullback.fst _ _

/-- The theories over the simplices of the space. -/
abbrev valueSpace : SSet.{0} :=
  pullback (proj r c) (singPlanes π)

/-- The tangles labelled over a singular simplex, in those labelled in the space. -/
def simplexIncl {L : SimplexCategoryᵒᵖ} (s : (singularSpace X).obj L) :
    simplexLabels ((singPlanes π).app L s) ⟶
      Labelled (pathStart π) ⋙ tensorRight (SSet.stdSimplex.obj L.unop) :=
  Functor.whiskerRight (Labelled.map (pathMap ((TopCat.of X).toSSetObjEquiv L s) fun _ ↦ rfl)
    fun _ ↦ rfl) _

variable {c π} in
/-- A simplex of theories restricts to `c` on the empty tangles. -/
theorem theories_map_base {L : SimplexCategoryᵒᵖ} (t : (theories c π).obj L) :
    Functor.whiskerRight (emptyLabelled (pathStart π)) _ ≫
        (show Labelled (pathStart π) ⋙ tensorRight (SSet.stdSimplex.obj L.unop) ⟶ Z from
          (theoriesι c π).app L t) = tensorFst _ _ ≫ c := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := mapSpace.precomp (emptyLabelled (pathStart π)) Z)
    (g := SSet.const (X := Δ[0]) (mapSpace.ofHom c))) L) t).trans ?_
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)
  rfl

/-- The theory over a singular simplex given by a theory on the space. -/
def readSimplex {L : SimplexCategoryᵒᵖ} (p : (singularSpace X ⊗ theories c π).obj L) :
    Simplex (r := r) c L where
  base := (singPlanes π).app L p.1
  map := simplexIncl π p.1 ≫ (theoriesι c π).app L p.2
  map_base := by
    refine Eq.trans ?_ (theories_map_base p.2)
    refine (Category.assoc _ _ _).symm.trans (congrArg
      (fun w ↦ w ≫ ((theoriesι c π).app L p.2 : Labelled (pathStart π) ⋙
        tensorRight (SSet.stdSimplex.obj L.unop) ⟶ Z)) ?_)
    exact (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg (fun w ↦ Functor.whiskerRight w _) (emptyLabelled_map _ _))

/-- The tangles labelled over a simplex go into those labelled in the space naturally. -/
theorem act_simplexIncl {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (s : (singularSpace X).obj L)
    (h : (planeSimplices r e n).map θ ((singPlanes π).app L s) =
        (singPlanes π).app L' ((singularSpace X).map θ s)) :
    act θ h ≫ simplexIncl π s =
      simplexIncl π ((singularSpace X).map θ s) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map θ.unop)) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  simp only [act, simplexIncl, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc]
  dsimp only [tensorRight, tensoringRight, Functor.flip_obj_map, Functor.flip_map_app,
    curriedTensor_obj_map, curriedTensor_map_app]
  erw [whisker_exchange]
  rw [← comp_whiskerRight_assoc, ← NatTrans.comp_app]
  refine congrArg (fun F ↦ NatTrans.app F K ▷ _ ≫ _) ?_
  exact NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

/-- The theories over simplices given by theories on the space. -/
def readingHom : singularSpace X ⊗ theories c π ⟶ space r c where
  app L := ↾readSimplex c π
  naturality L L' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Simplex.ext' (show (singPlanes π).app L' ((singularSpace X).map θ p.1) =
      (planeSimplices r e n).map θ ((singPlanes π).app L p.1) from
        NatTrans.naturality_apply (singPlanes π) θ p.1) fun h ↦ ?_
    have ht : (theoriesι c π).app L' ((theories c π).map θ p.2) =
        (mapSpace (Labelled (pathStart π)) Z).map θ ((theoriesι c π).app L p.2) :=
      NatTrans.naturality_apply (theoriesι c π) θ p.2
    have hθ : (planeSimplices r e n).map θ ((singPlanes π).app L p.1) =
        (singPlanes π).app L' ((singularSpace X).map θ p.1) :=
      (NatTrans.naturality_apply (singPlanes π) θ p.1).symm
    have hcomp : act (𝟙 L') h ≫ act θ rfl = act θ hθ :=
      (act_comp θ (𝟙 L') rfl h (by rw [Category.comp_id]; exact hθ)).trans
        (by simp only [Category.comp_id]; rfl)
    have e := congrArg (· ≫ ((theoriesι c π).app L p.2 : Labelled (pathStart π) ⋙
      tensorRight (SSet.stdSimplex.obj L.unop) ⟶ Z))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ simplexIncl π p.1) hcomp).trans
        (act_simplexIncl π θ p.1 hθ)))
    exact e.trans (congrArg (simplexIncl π ((singularSpace X).map θ p.1) ≫ ·) ht).symm

/-- The values of a theory over the simplices of the space. -/
def readingValue : singularSpace X ⊗ theories c π ⟶ valueSpace c π :=
  pullback.lift (readingHom c π) (fst _ _) (show readingHom c π ≫ proj r c =
    fst (singularSpace X) (theories c π) ≫ singPlanes π from rfl)

/-- **The section of a theory.** -/
def reading : theories c π ⟶ sectionSpace (pullback.snd (proj r c) (singPlanes π)) :=
  pullback.lift (MonoidalClosed.curry (readingValue c π)) (toUnit _) (by
    rw [← MonoidalClosed.curry_natural_right, show readingValue c π ≫ pullback.snd _ _ =
      fst (singularSpace X) (theories c π) from pullback.lift_snd _ _ _,
      ← MonoidalClosed.curry_natural_left, whiskerLeft_fst])

variable {π}

/-- Restriction of theories along a map over the planes. -/
def restrictTheories (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) : theories c π' ⟶ theories c π :=
  pullback.map _ _ _ _ (mapSpace.precomp (Labelled.map (pathMap f hf) fun _ ↦ rfl) Z) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (mapSpace.precomp · Z)
      (emptyLabelled_map (pathMap f hf) fun _ ↦ rfl).symm).trans (mapSpace.precomp_comp _ _ _)))
    (by simp)

/-- The map of a restricted theory. -/
theorem restrictTheories_ι (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    restrictTheories c f hf ≫ theoriesι c π =
      theoriesι c π' ≫ mapSpace.precomp (Labelled.map (pathMap f hf) fun _ ↦ rfl) Z :=
  pullback.lift_fst _ _ _

/-- Values are carried along a map over the planes. -/
def valueMap (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) : valueSpace c π ⟶ valueSpace c π' :=
  pullback.map _ _ _ _ (𝟙 _) (TopCat.toSSet.map (TopCat.ofHom f)) (𝟙 _) (by simp) (by
    rw [Category.comp_id, ← Functor.map_comp]
    exact congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext fun x ↦ (hf x).symm)))

/-- **The section of a restricted theory is the restricted section.** -/
theorem reading_naturality (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    restrictTheories c f hf ≫ reading c π ≫ sectionSpaceι _ ≫
        (ihom (singularSpace X)).map (valueMap c f hf) =
      reading c π' ≫ sectionSpaceι _ ≫
        (MonoidalClosed.pre (TopCat.toSSet.map (TopCat.ofHom f))).app (valueSpace c π') := by
  rw [reading, reading, pullback.lift_fst_assoc, pullback.lift_fst_assoc]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
  refine pullback.hom_ext ?_ ?_
  · simp only [valueMap, readingValue, pullback.lift_fst, Category.assoc, Category.comp_id]
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    have hs : (singPlanes π).app L p.1 =
        (singPlanes π').app L ((TopCat.toSSet.map (TopCat.ofHom f)).app L p.1) :=
      ((TopCat.of (Planes r e n)).toSSetObjEquiv L).injective
        (ContinuousMap.ext fun x ↦ (hf _).symm)
    refine Simplex.ext' hs fun h ↦ ?_
    have ht : (theoriesι c π).app L ((restrictTheories c f hf).app L p.2) =
        (mapSpace.precomp (Labelled.map (pathMap f hf) fun _ ↦ rfl) Z).app L
          ((theoriesι c π').app L p.2) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (restrictTheories_ι c f hf) L) p.2
    refine Eq.trans ?_ (congrArg (simplexIncl π p.1 ≫ ·) ht).symm
    refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun z ↦ ?_)
    refine congrArg (fun w ↦ ((((theoriesι c π').app L p.2 :) : _ ⟶ Z).app K).app l w) ?_
    refine Prod.ext (LabelledSimplex.ext_label rfl fun q _ _ ↦ Subtype.ext (Prod.ext ?_ rfl)) ?_
    · exact congrArg (⇑f ∘ ⇑((TopCat.of X).toSSetObjEquiv L p.1)) (stdSimplex.map_id_apply _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id L.unop) l) z.2
  · simp only [valueMap, readingValue, pullback.lift_snd, Category.assoc]
    rw [show pullback.lift (readingHom c π) (fst (singularSpace X) (theories c π)) _ ≫
        pullback.snd (proj r c) (singPlanes π) ≫ TopCat.toSSet.map (TopCat.ofHom f) =
          fst (singularSpace X) (theories c π) ≫ TopCat.toSSet.map (TopCat.ofHom f) from
      pullback.lift_snd_assoc _ _ _ _, whiskerLeft_fst_assoc, whiskerRight_fst]

end TangleGeneral.Descent
