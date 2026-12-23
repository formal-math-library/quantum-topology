import Canon.TangleGeneral.Assembly.Proofs.BandSlices
import Canon.TangleGeneral.Descent.Proofs.Fibration
import Canon.TangleGeneral.Glued.Proofs.SectionsSlices
import Canon.TangleGeneral.Local.Proofs.DiagonalFibre

/-!
# Configurations on a band read on its slices

At a vertex the configurations over the band which are a given map on the empty tangles are, up
to a weak equivalence, the theories on the tangles labelled on the slice, and their values over
the slice are the sections of these theories.  So where reading these theories is a weak
equivalence, reading the configurations at the vertex on the slice is one.

## Main results

* `TangleGeneral.isWeakEquivalence_slice_read`: at a vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Local (Diagram prism prismed sing singMap)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace singPlanes)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

/-- A configuration over a simplex of the band, read there, from its map. -/
theorem bandSimplex_eq {r e n : ℕ} {T E : SSet.{0}} {Z : Diagram (e + n)}
    (c : HigherBord.IntN (e + n) ⟶ Z) {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n)}
    (α : elementDegree T ⋙ prism (HigherBord.IntN (e + n)) ⟶ P) (q : E ⟶ T)
    (k : E ⟶ Descent.planeSimplices r e n)
    (φ : Descent.planeMembers k ⟶ (CategoryOfElements.map q).op ⋙ P)
    (hφ : ∀ s, (Descent.membersBase k).app s ≫ φ.app s =
      α.app ((CategoryOfElements.map q).op.obj s))
    {L : SimplexCategoryᵒᵖ} (z : (overBand c α q).obj L) (s : E.obj L)
    (hs : (pullback.snd (configurationsLabel c α) q).app L z = s)
    (M : P.obj (element (q.app L s)) ⟶ Z) (hM : overBandConf c α q z = ⟨q.app L s, M⟩)
    (y : Descent.Simplex (r := r) c L) (hy : k.app L s = y.base)
    (hy' : ∀ e' : (Descent.planeSimplices r e n).map (𝟙 L) y.base = k.app L s,
      Descent.act (𝟙 L) e' ≫ y.map = φ.app (element s) ≫ M) :
    bandSimplex c α q k φ hφ z = y := by
  subst hs
  refine Descent.Simplex.ext' hy fun h ↦ ?_
  refine (hy' h).trans (congrArg (φ.app _ ≫ ·) ?_)
  rw [overBandMap]
  have : ∀ (x : Glued.OverSimplex P Z L) (s' : T.obj L) (M' : P.obj (element s') ⟶ Z)
      (_ : x = ⟨s', M'⟩) (h' : T.map (𝟙 L) x.base = s'), M' = x.read (𝟙 L) h' := by
    rintro _ s' M' rfl h'
    exact (Glued.OverSimplex.read_id _ h').symm
  exact this _ _ _ hM _

variable {r e n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P) (π : C(P × B, Planes r e n)) {X : Type} [TopologicalSpace X]
  (πX : C(X, Planes r e n)) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)
  {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)

/-- The empty tangles on the band over the simplices of a vertex. -/
def sliceBase (t : T _⦋0⦌) : (Functor.const SimplexCategory).obj (HigherBord.IntN (e + n)) ⟶
    vertexElement t ⋙ bandLabels q π where
  app m := (bandBase q π).app (element (vertexSimplex t (op m)))
  naturality _ _ f := (bandBase q π).naturality (elementMap f.op (vertexSimplex_map t f.op))

/-- The projection carries them to the empty tangles on the slice. -/
theorem sliceBase_projection (t : T _⦋0⦌) (m : SimplexCategory) :
    (sliceBase q π t).app m ≫ (sliceProjection q π t).app m =
      emptyLabelled (pathStart (slicePlanes q π t)) :=
  emptyLabelled_map _ _

/-- The maps out of the tangles on the band over the simplices of a vertex which are `c` on the
empty tangles. -/
abbrev sliceConfigurations (t : T _⦋0⦌) : SSet.{0} :=
  pullback (singMap (Local.baseMap (sliceBase q π t)) Z :
      sing (prismed (vertexElement t ⋙ bandLabels q π)) Z ⟶
        mapSpace (HigherBord.IntN (e + n)) Z)
    (SSet.const (X := Δ[0]) (mapSpace.ofHom c))

/-- They are configurations over the vertex. -/
def sliceConfigurationsIncl (t : T _⦋0⦌) : sliceConfigurations q π c t ⟶ bandFibre q π c :=
  pullback.map _ _ _ _ (singVertex (prismedOver (bandLabels q π)) Z t) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (singVertex_value Z (baseOver (bandBase q π)) t).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **They are the fibre over the vertex.** -/
theorem isPullback_sliceConfigurationsIncl (t : T _⦋0⦌) :
    IsPullback (sliceConfigurationsIncl q π c t) (SSet.stdSimplex.isTerminalObj₀.from _)
      (bandFibreLabel q π c) (SSet.const (X := Δ[0]) t) := by
  have top : IsPullback (sliceConfigurationsIncl q π c t) (pullback.fst _ _ :
      sliceConfigurations q π c t ⟶ sing (prismed (vertexElement t ⋙ bandLabels q π)) Z)
      (bandFibreι q π c) (singVertex (prismedOver (bandLabels q π)) Z t) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _)
      (h₂₂ := bandRestrict q π Z) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip
    have e₁ : sliceConfigurationsIncl q π c t ≫ pullback.snd (bandRestrict q π Z)
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) = pullback.snd _ _ :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e₁]
    exact Eq.subst (motive := fun g ↦ IsPullback
        (pullback.snd (singMap (Local.baseMap (sliceBase q π t)) Z)
          (SSet.const (X := Δ[0]) (mapSpace.ofHom c)))
        (pullback.fst (singMap (Local.baseMap (sliceBase q π t)) Z)
          (SSet.const (X := Δ[0]) (mapSpace.ofHom c)))
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) g)
      (singVertex_value Z (baseOver (bandBase q π)) t).symm
      (IsPullback.of_hasPullback _ _).flip
  have h := top.paste_vert (isPullback_singVertex (prismedOver (bandLabels q π)) Z t)
  convert h using 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The simplices of planes of the band, over the slice at a vertex. -/
theorem sliceIncl_bandPlaneSimplices (hb : ∀ z, πX (b z) = π z) (t : T _⦋0⦌) :
    sliceIncl t ≫ bandPlaneSimplices q πX b = singPlanes (slicePlanes q π t) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine ((TopCat.of (Planes r e n)).toSSetObjEquiv L).injective (ContinuousMap.ext fun z ↦ ?_)
  refine (hb _).trans (congrArg π ?_)
  exact bandMap_vertexSimplex q t L (z, (TopCat.of B).toSSetObjEquiv L σ z)

/-- The simplex of planes of a simplex of the band at a vertex. -/
theorem bandPlaneSimplices_vertex (hb : ∀ z, πX (b z) = π z) (t : T _⦋0⦌)
    (L : SimplexCategoryᵒᵖ) (σ : (singularSpace B).obj L) :
    (bandPlaneSimplices q πX b).app L (σ, vertexSimplex t L) =
      (singPlanes (slicePlanes q π t)).app L σ := by
  refine ((TopCat.of (Planes r e n)).toSSetObjEquiv L).injective (ContinuousMap.ext fun z ↦ ?_)
  exact (hb _).trans
    (congrArg π (bandMap_vertexSimplex q t L (z, (TopCat.of B).toSSetObjEquiv L σ z)))

/-- The theories over the slice, among those over the band. -/
def sliceValues (t : T _⦋0⦌) : Descent.valueSpace c (slicePlanes q π t) ⟶
    pullback (Descent.proj r c) (bandPlaneSimplices q πX b) :=
  pullback.map _ _ _ _ (𝟙 _) (sliceIncl t) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (sliceIncl_bandPlaneSimplices q π πX b hb t).symm)

/-- They are the theories over the band above the slice. -/
theorem isPullback_sliceValues (t : T _⦋0⦌) :
    IsPullback (pullback.snd _ _) (sliceValues q π πX b hb c t) (sliceIncl t)
      (pullback.snd (Descent.proj r c) (bandPlaneSimplices q πX b)) := by
  refine (IsPullback.of_right
    (h₁₂ := pullback.fst (Descent.proj r c) (bandPlaneSimplices q πX b))
    (h₂₂ := bandPlaneSimplices q πX b) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (Descent.proj r c) (bandPlaneSimplices q πX b))).flip
  rw [pullback.lift_fst, Category.comp_id, sliceIncl_bandPlaneSimplices q π πX b hb t]
  exact IsPullback.of_hasPullback _ _

/-- The theories on the slice, as configurations on the band. -/
def sliceToBand (t : T _⦋0⦌) : Descent.theories c (slicePlanes q π t) ⟶ bandFibre q π c :=
  Local.fibreProjection (sliceBase q π t) c (sliceProjection q π t)
    (sliceBase_projection q π t) ≫ sliceConfigurationsIncl q π c t

/-- The maps of these configurations. -/
theorem sliceToBand_fst (t : T _⦋0⦌) :
    sliceToBand q π c t ≫ bandFibreι q π c = Descent.theoriesι c (slicePlanes q π t) ≫
      singMap (Local.projection (sliceProjection q π t)) Z ≫
        singVertex (prismedOver (bandLabels q π)) Z t :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _))))

/-- They lie over the vertex. -/
theorem sliceToBand_label (t : T _⦋0⦌) :
    sliceToBand q π c t ≫ configurationsLabel c (baseOver (bandBase q π)) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) t := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (isPullback_sliceConfigurationsIncl q π c t).w).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.const (X := Δ[0]) t) ?_)
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The configurations at a vertex, read on the slice, are read as theories there. -/
theorem sliceConfigurations_read (t : T _⦋0⦌) :
    singularSpace B ◁ sliceToBand q π c t ≫
        slicePoint (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
          (snd (singularSpace B) T)).flip ≫
        bandHom c (baseOver (bandBase q π)) (snd (singularSpace B) T) (bandPlaneSimplices q πX b)
          (bandMembers q π πX b hb) (membersBase_bandMembers q π πX b hb) =
      Descent.readingHom c (slicePlanes q π t) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let sq := (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
    (snd (singularSpace B) T)).flip
  let w : (overBand c (baseOver (bandBase q π)) (snd (singularSpace B) T)).obj L :=
    (slicePoint sq).app L ((singularSpace B ◁ sliceToBand q π c t).app L z)
  have e₂ : slicePoint sq ≫ pullback.snd (configurationsLabel c (baseOver (bandBase q π)))
      (snd (singularSpace B) T) =
        singularSpace B ◁ configurationsLabel c (baseOver (bandBase q π)) := sq.lift_fst _ _ _
  have e₁ : slicePoint sq ≫ pullback.fst (configurationsLabel c (baseOver (bandBase q π)))
      (snd (singularSpace B) T) = snd (singularSpace B) (bandFibre q π c) := sq.lift_snd _ _ _
  have h₂ : (pullback.snd (configurationsLabel c (baseOver (bandBase q π)))
      (snd (singularSpace B) T)).app L w =
        (z.1, (configurationsLabel c (baseOver (bandBase q π))).app L
          ((sliceToBand q π c t).app L z.2)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₂ L)
      ((singularSpace B ◁ sliceToBand q π c t).app L z)
  have h₁ : (pullback.fst (configurationsLabel c (baseOver (bandBase q π)))
      (snd (singularSpace B) T)).app L w = (sliceToBand q π c t).app L z.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₁ L)
      ((singularSpace B ◁ sliceToBand q π c t).app L z)
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (sliceToBand_fst q π c t) L) z.2
  have hconf : overBandConf c (baseOver (bandBase q π)) (snd (singularSpace B) T) w =
      ⟨vertexSimplex t L, Functor.whiskerRight ((sliceProjection q π t).app L.unop) _ ≫
        (Descent.theoriesι c (slicePlanes q π t)).app L z.2⟩ :=
    (congrArg (fun v ↦ (bandFibreι q π c).app L v) h₁).trans h₃
  have hbase : (configurationsLabel c (baseOver (bandBase q π))).app L
      ((sliceToBand q π c t).app L z.2) = vertexSimplex t L :=
    congrArg (fun v ↦ v.base) h₃
  have hk : (bandPlaneSimplices q πX b).app L (z.1, vertexSimplex t L) =
      (singPlanes (slicePlanes q π t)).app L z.1 :=
    bandPlaneSimplices_vertex q π πX b hb t L z.1
  refine bandSimplex_eq c _ _ _ _ (membersBase_bandMembers q π πX b hb) w
    (z.1, vertexSimplex t L) (h₂.trans (Prod.ext rfl hbase)) _ hconf
    (Descent.readSimplex c (slicePlanes q π t) z) hk fun h ↦ ?_
  · refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun p ↦ ?_)
    refine congrArg (fun v ↦ ((((Descent.theoriesι c (slicePlanes q π t)).app L z.2 :) :
      _ ⟶ Z).app K).app l v) ?_
    refine Prod.ext (LabelledSimplex.ext_label rfl fun x _ _ ↦ Subtype.ext (Prod.ext ?_ rfl))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv p.2)))
    exact congrArg (⇑((TopCat.of B).toSSetObjEquiv L z.1)) (stdSimplex.map_id_apply _)

/-- Read into the families over the slice, they are the sections of the theories. -/
theorem sliceToBand_toSlices (t : T _⦋0⦌) :
    sliceToBand q π c t ≫
        toSlices (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
          (snd (singularSpace B) T)).flip
          (bandValue c (baseOver (bandBase q π)) (snd (singularSpace B) T)
            (bandPlaneSimplices q πX b) (bandMembers q π πX b hb)
            (membersBase_bandMembers q π πX b hb))
          (bandValue_snd c _ _ _ _ _) =
      Descent.reading c (slicePlanes q π t) ≫
        sliceFamilies (isPullback_sliceValues q π πX b hb c t) := by
  let sq := (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
    (snd (singularSpace B) T)).flip
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (MonoidalClosed.curry_natural_left _ _).symm)).trans (Eq.trans ?_
        ((congrArg MonoidalClosed.curry rfl).trans
          ((MonoidalClosed.curry_natural_right _ _).trans
            (((congrArg (· ≫ (ihom (singularSpace B)).map (sliceValues q π πX b hb c t))
              (pullback.lift_fst _ _ _ : Descent.reading c (slicePlanes q π t) ≫
                sectionSpaceι _ = MonoidalClosed.curry
                  (Descent.readingValue c (slicePlanes q π t))).symm).trans
                (Category.assoc _ _ _)).trans
              ((congrArg (_ ≫ ·) (sliceFamilies_fst _).symm).trans (Category.assoc _ _ _).symm)))))
    refine congrArg MonoidalClosed.curry (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (slicePoint sq ≫ ·) (pullback.lift_fst _ _ _)))).trans
          ((sliceConfigurations_read q π πX b hb c t).trans ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·)
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm)
      exact (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (slicePoint sq ≫ ·) (pullback.lift_snd _ _ _)).trans
          (sq.lift_fst _ _ _)))).trans ?_)
      refine ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (singularSpace B ◁ ·) (sliceToBand_label q π c t))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ sliceIncl t) (pullback.lift_snd _ _ _)).symm
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      simp only [Category.assoc, lift_snd, whiskerLeft_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ SSet.const (X := Δ[0]) t) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toSlices_proj _ _ _)).trans
      (sliceToBand_label q π c t))).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) (sliceFamilies_proj _).symm).trans (Category.assoc _ _ _).symm))
    refine Eq.trans (congrArg (· ≫ SSet.const (X := Δ[0]) t)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) (Category.assoc _ _ _)

/-- **Reading the configurations at a vertex on the slice is a weak equivalence** when reading
the theories on the slice is one. -/
theorem isWeakEquivalence_slice_read (hZ : Local.IsTarget Z) (t : T _⦋0⦌)
    (hread : Canon.IsWeakEquivalence (Descent.reading c (slicePlanes q π t))) :
    Canon.IsWeakEquivalence
      (pullback.map (configurationsLabel c (baseOver (bandBase q π))) (SSet.const (X := Δ[0]) t)
        (alongSndProj (pullback.snd (Descent.proj r c) (bandPlaneSimplices q πX b)))
        (SSet.const t)
        (toSlices (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
          (snd (singularSpace B) T)).flip
          (bandValue c (baseOver (bandBase q π)) (snd (singularSpace B) T)
            (bandPlaneSimplices q πX b) (bandMembers q π πX b hb)
            (membersBase_bandMembers q π πX b hb))
          (bandValue_snd c _ _ _ _ _)) (𝟙 _) (𝟙 _) (by simp [toSlices_proj]) (by simp)) := by
  have hκ := Local.isWeakEquivalence_fibreProjection (sliceBase q π t) c (sliceProjection q π t)
    (sliceBase_projection q π t) (fun _ ↦ inferInstanceAs (Mono (emptyLabelled _)))
    (isLocal_sliceProjection q π t) hZ
  have sqJ := isPullback_sliceConfigurationsIncl q π c t
  have sqF := isPullback_sliceFamilies (isPullback_sliceValues q π πX b hb c t)
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (hκ.comp (.of_isIso sqJ.isoPullback.hom))).1 ?_
  refine Eq.subst (motive := Canon.IsWeakEquivalence) ?_
    (hread.comp (.of_isIso sqF.isoPullback.hom))
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sqF.isoPullback_hom_fst).trans
    (sliceToBand_toSlices q π πX b hb c t).symm)).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans
    (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) sqJ.isoPullback_hom_fst)).symm

end TangleGeneral
