import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Family

/-!
# Classification along an embedding of indices

An embedding of multi-indices which takes one direction to another and vanishing above the one to
vanishing above the other carries classification in the one direction to classification in the
other. In particular classification in a later direction commutes with fixing an earlier index.

## Main results

* `BraidedDualizability.BrTensModel.DirectionEmbedding.classifyGammaIso`: restriction along the
  embedding commutes with classification of diagrams over finite pointed sets.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace

/-- An embedding of multi-indices taking the direction `i` to `i'`: lines along the one go to
lines along the other, and vanishing above the one to vanishing above the other. -/
structure DirectionEmbedding {n m : ℕ} (e : MultiSimplex n ⥤ MultiSimplex m) (i : Fin n)
    (i' : Fin m) where
  /-- Lines along `i` go to lines along `i'`. -/
  line : directionFunctors i ⋙ (Functor.whiskeringRight _ _ _).obj e ≅ e ⋙ directionFunctors i'
  /-- Vanishing above `i` goes to vanishing above `i'`. -/
  zero : ∀ k, e.obj (zeroAbove i k) ≅ zeroAbove i' (e.obj k)
  /-- Projections to the indices vanishing above go to such projections. -/
  map_toZeroAbove : ∀ k, e.map (toZeroAbove i k) ≫ (zero k).hom = toZeroAbove i' (e.obj k)
  /-- The entry at `i'` is that at `i`. -/
  index : Pi.eval (fun _ : Fin n ↦ SimplexCategory) i ≅ e ⋙ Pi.eval _ i'

/-- A commuting square of maps of diagrams, evaluated along a commuting square of indices. -/
theorem app_map_square {J C : Type*} [Category J] [Category C] {A A' B B' : J ⥤ C} {f : A ⟶ A'}
    {φ : A ⟶ B} {φ' : A' ⟶ B'} {g : B ⟶ B'} (h : f ≫ φ' = φ ≫ g) {x x' y z : J} {a : x ⟶ y}
    {b : y ⟶ z} {c : x ⟶ x'} {d : x' ⟶ z} (hc : a ≫ b = c ≫ d) :
    (f.app x ≫ A'.map a) ≫ φ'.app y ≫ B'.map b = (φ.app x ≫ B.map c) ≫ g.app x' ≫ B'.map d := by
  rw [Category.assoc, φ'.naturality_assoc, ← Functor.map_comp, Category.assoc, g.naturality_assoc,
    ← Functor.map_comp, hc, ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, h]

/-- A commuting square of maps of diagrams, evaluated along a map of indices. -/
theorem app_map_square_left {J C : Type*} [Category J] [Category C] {A A' B B' : J ⥤ C}
    {f : A ⟶ A'} {φ : A ⟶ B} {φ' : A' ⟶ B'} {g : B ⟶ B'} (h : f ≫ φ' = φ ≫ g) {x z : J}
    (b : x ⟶ z) : f.app x ≫ φ'.app x ≫ B'.map b = (φ.app x ≫ B.map b) ≫ g.app z := by
  simpa using app_map_square h (a := 𝟙 x) (b := b) (c := b) (d := 𝟙 z) (by simp)

namespace DirectionEmbedding

variable {n m : ℕ} {e : MultiSimplex n ⥤ MultiSimplex m} {i : Fin n} {i' : Fin m}
  (E : DirectionEmbedding e i i') (X : MultiSimplicialSpace.{u} m)

/-- The vertices along the one direction are those along the other. -/
def verticesIso : e.op ⋙ directionVertices i' X ≅ directionVertices i (e.op ⋙ X) :=
  NatIso.ofComponents
    (fun K ↦ Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (NatIso.op (E.line.app K.unop)) X) _)
    fun {K L} u ↦ by
      refine NatTrans.ext (funext fun a ↦ ?_)
      have h := congrArg (fun φ ↦ (X.map (NatTrans.app φ a.unop).op).app (op ⦋0⦌))
        (E.line.hom.naturality u.unop)
      simp only [NatTrans.comp_app, op_comp, Functor.map_comp] at h
      exact h.symm

/-- Objects along the one direction go to objects along the other. -/
theorem directionObjects_le (K : (MultiSimplex n)ᵒᵖ) :
    directionObjects i' X (e.op.obj K) ≤
      (directionObjects i (e.op ⋙ X) K).preimage ((E.verticesIso X).hom.app K) := by
  rintro l _ ⟨x, hx, rfl⟩
  let Z : (MultiSimplex n)ᵒᵖ := op (zeroAbove i K.unop)
  let a := (directionVertices i' X).map (E.zero K.unop).hom.op ≫ (E.verticesIso X).hom.app Z
  refine ⟨a.app l x, SSet.core_le_preimage a l hx, ?_⟩
  have h : (directionVertices i' X).map (toZeroAbove i' (e.obj K.unop)).op ≫
      (E.verticesIso X).hom.app K =
        a ≫ (directionVertices i (e.op ⋙ X)).map (toZeroAbove i K.unop).op := by
    rw [← E.map_toZeroAbove, op_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((E.verticesIso X).hom.naturality (toZeroAbove i K.unop).op)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h l) x).symm

/-- Objects along the other direction come from objects along the one. -/
theorem le_directionObjects (K : (MultiSimplex n)ᵒᵖ) :
    directionObjects i (e.op ⋙ X) K ≤
      (directionObjects i' X (e.op.obj K)).preimage ((E.verticesIso X).inv.app K) := by
  rintro l _ ⟨x, hx, rfl⟩
  let Z : (MultiSimplex n)ᵒᵖ := op (zeroAbove i K.unop)
  let a := (E.verticesIso X).inv.app Z ≫ (directionVertices i' X).map (E.zero K.unop).inv.op
  refine ⟨a.app l x, SSet.core_le_preimage a l hx, ?_⟩
  have h : (directionVertices i (e.op ⋙ X)).map (toZeroAbove i K.unop).op ≫
      (E.verticesIso X).inv.app K =
        a ≫ (directionVertices i' X).map (toZeroAbove i' (e.obj K.unop)).op := by
    rw [← E.map_toZeroAbove, Category.assoc, ← Functor.map_comp, ← op_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact (E.verticesIso X).inv.naturality (toZeroAbove i K.unop).op
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h l) x).symm

/-- The classifications along the two directions agree as families. -/
def classifyFamilyIso : e.op ⋙ classifyFamily i' X ≅ classifyFamily i (e.op ⋙ X) :=
  NatIso.ofComponents
    (fun K ↦
      { hom := pinnedDiagramMap _ (E.directionObjects_le X K)
        inv := pinnedDiagramMap _ (E.le_directionObjects X K)
        hom_inv_id := (pinnedDiagramMap_comp _ _ (E.directionObjects_le X K)
          (E.le_directionObjects X K)
          (fun l x hx ↦ E.le_directionObjects X K l (E.directionObjects_le X K l hx))).symm.trans
            ((pinnedDiagramMap_congr ((E.verticesIso X).hom_inv_id_app K) _
              (fun _ _ h ↦ h)).trans (pinnedDiagramMap_id _ _))
        inv_hom_id := (pinnedDiagramMap_comp _ _ (E.le_directionObjects X K)
          (E.directionObjects_le X K)
          (fun l x hx ↦ E.directionObjects_le X K l (E.le_directionObjects X K l hx))).symm.trans
            ((pinnedDiagramMap_congr ((E.verticesIso X).inv_hom_id_app K) _
              (fun _ _ h ↦ h)).trans (pinnedDiagramMap_id _ _)) })
    fun {K L} u ↦ by
      refine (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage i' X (e.op.map u))
        (E.directionObjects_le X L) (fun l x hx ↦ ?_)).symm.trans
        ((pinnedDiagramMap_congr ((E.verticesIso X).hom.naturality u) _ _).trans
          (pinnedDiagramMap_comp _ _ (E.directionObjects_le X K)
            (directionObjects_le_preimage i (e.op ⋙ X) u) (fun l x hx ↦ ?_)))
      · exact E.directionObjects_le X L l (directionObjects_le_preimage i' X (e.op.map u) l hx)
      · exact directionObjects_le_preimage i (e.op ⋙ X) u l (E.directionObjects_le X K l hx)

/-- The classification along the other direction, restricted, is that along the one. -/
def classifyIso :
    e.op ⋙ MultiSimplicialSpace.classify i' X ≅ MultiSimplicialSpace.classify i (e.op ⋙ X) :=
  NatIso.ofComponents
    (fun K ↦ ((E.classifyFamilyIso X).app K).app (op (e.obj K.unop i')) ≪≫
      ((classifyFamily i (e.op ⋙ X)).obj K).mapIso (E.index.app K.unop).op)
    fun {_ _} u ↦ app_map_square ((E.classifyFamilyIso X).hom.naturality u)
      (congrArg Quiver.Hom.op (E.index.hom.naturality u.unop)).symm

/-- The agreement of classifications is natural in the multi-simplicial space. -/
def classifyFunctorIso :
    MultiSimplicialSpace.classifyFunctor.{u} i' ⋙ (Functor.whiskeringLeft _ _ _).obj e.op ≅
      (Functor.whiskeringLeft _ _ _).obj e.op ⋙ MultiSimplicialSpace.classifyFunctor i :=
  NatIso.ofComponents E.classifyIso fun {X Y} F ↦ by
    refine NatTrans.ext (funext fun K ↦ ?_)
    have h : pinnedDiagramMap _ (directionObjects_le_preimage_map i' F (e.op.obj K)) ≫
        (E.classifyFamilyIso Y).hom.app K = (E.classifyFamilyIso X).hom.app K ≫
          pinnedDiagramMap _
            (directionObjects_le_preimage_map i (Functor.whiskerLeft e.op F) K) := by
      refine (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage_map i' F (e.op.obj K))
        (E.directionObjects_le Y K) (fun l x hx ↦ ?_)).symm.trans
        ((pinnedDiagramMap_congr (NatTrans.ext (funext fun a ↦ ?_)) _ _).trans
          (pinnedDiagramMap_comp _ _ (E.directionObjects_le X K)
            (directionObjects_le_preimage_map i (Functor.whiskerLeft e.op F) K)
            (fun l x hx ↦ ?_)))
      · exact E.directionObjects_le Y K l (directionObjects_le_preimage_map i' F _ l hx)
      · exact congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌))
          (F.naturality ((E.line.hom.app K.unop).app a.unop).op).symm
      · exact directionObjects_le_preimage_map i _ K l (E.directionObjects_le X K l hx)
    exact app_map_square_left h (E.index.hom.app K.unop).op

/-- Restriction of the indices of a diagram over finite pointed sets along the embedding. -/
abbrev restrictGamma (e : MultiSimplex n ⥤ MultiSimplex m) (A : GammaSpace.{u} m) :
    GammaSpace.{u} n :=
  (𝟭 SegalGamma).prod e.op ⋙ A

/-- The levels of a restricted diagram are the restricted levels. -/
def levelsRestrictIso (A : GammaSpace.{u} m) :
    A.levels ⋙ (Functor.whiskeringLeft _ _ _).obj e.op ≅ (restrictGamma e A).levels :=
  NatIso.ofComponents
    (fun γ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {γ γ'} φ ↦ NatTrans.ext (funext fun K ↦ by
      show A.map (Prod.mkHom φ (𝟙 (e.op.obj K))) ≫ 𝟙 _ =
        𝟙 _ ≫ A.map (Prod.mkHom φ (e.op.map (𝟙 K)))
      rw [e.op.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A restricted classification is the classification of the levels, restricted. -/
def classifyLevelsIso (A : GammaSpace.{u} m) :
    restrictGamma e (GammaSpace.classify i' A) ≅ Functor.uncurry.obj (A.levels ⋙
      MultiSimplicialSpace.classifyFunctor i' ⋙ (Functor.whiskeringLeft _ _ _).obj e.op) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restriction along the embedding commutes with classification over finite pointed sets. -/
def classifyGammaIso (A : GammaSpace.{u} m) :
    restrictGamma e (GammaSpace.classify i' A) ≅ GammaSpace.classify i (restrictGamma e A) :=
  classifyLevelsIso A ≪≫
    Functor.uncurry.mapIso (Functor.isoWhiskerLeft A.levels E.classifyFunctorIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (levelsRestrictIso A)
        (MultiSimplicialSpace.classifyFunctor i))

end DirectionEmbedding

end BraidedDualizability.BrTensModel
