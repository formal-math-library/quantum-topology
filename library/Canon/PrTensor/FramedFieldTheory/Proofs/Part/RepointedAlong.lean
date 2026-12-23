/-
Labelled pins as cells of a change of objects.
-/
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledPins
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LabelledLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality

/-!
# Labelled pins as cells of a change of objects

Pins labelled by the vertices of the space of new objects map to the cells of the change of
objects: a point keeps its cell and its paths, and takes its labels as new objects. The map is
natural in both indices, reads back as the pin with its labels, and is onto on vertices.

## Main definitions and results

* `BraidedDualizability.FramedPart.repointedAlongMap`
* `repointedObject_repointedAlongMap`, `repointedPin_repointedAlongMap`
* `repointedAlongMap_repointedι`, `repointedAlongMap_repointedObjectMap`,
  `repointedAlongMap_repointedPinsMap`: its three components, as maps.
* `exists_repointedAlongMap_eq`: every vertex of the cells is an image.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FramedPart

/-- Maps out of a discrete space agree when they agree on vertices. -/
theorem hom_ext_discrete {S : Type u} {X : SSet.{u}} {φ ψ : discrete.obj S ⟶ X}
    (h : ∀ s, φ.app (op ⦋0⦌) s = ψ.app (op ⦋0⦌) s) : φ = ψ :=
  NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s =>
    (NatTrans.naturality_apply φ (SimplexCategory.const Δ.unop ⦋0⦌ 0).op s).trans
      ((congrArg (X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) (h s)).trans
        (NatTrans.naturality_apply ψ (SimplexCategory.const Δ.unop ⦋0⦌ 0).op s).symm))

section Index

variable {n : ℕ}

/-- An index with its first entry apart, put back. -/
def relabelBack (K : Fin (n + 2) → SimplexCategory) :
    (consFunctor (n + 1)).obj (K 0, fun i => K i.succ) ⟶ K :=
  fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i

/-- The index of objects split off in the first direction, put back. -/
def zeroRowInv (n : ℕ) (a b : SimplexCategory) :
    (consFunctor (n + 1)).obj (⦋0⦌, fun i : Fin (n + 1) => cellIndex n a b i.succ) ⟶
      cellIndex n ⦋0⦌ b :=
  fun i => Fin.cases (𝟙 _) (fun i => eqToHom (cellIndex_tail a b i)) i

theorem relabelFirst_comp_relabelBack (K : Fin (n + 2) → SimplexCategory) :
    relabelFirst (n + 1) K ≫ relabelBack K = 𝟙 _ :=
  funext fun i => Fin.cases (show 𝟙 (K 0) ≫ 𝟙 (K 0) = 𝟙 (K 0) from Category.comp_id _)
    (fun i => show 𝟙 (K i.succ) ≫ 𝟙 (K i.succ) = 𝟙 (K i.succ) from Category.comp_id _) i

theorem relabelBack_comp_relabelFirst (K : Fin (n + 2) → SimplexCategory) :
    relabelBack K ≫ relabelFirst (n + 1) K = 𝟙 _ :=
  funext fun i => Fin.cases (show 𝟙 (K 0) ≫ 𝟙 (K 0) = 𝟙 (K 0) from Category.comp_id _)
    (fun i => show 𝟙 (K i.succ) ≫ 𝟙 (K i.succ) = 𝟙 (K i.succ) from Category.comp_id _) i

theorem zeroRowHom_comp_zeroRowInv (a b : SimplexCategory) :
    zeroRowHom n a b ≫ zeroRowInv n a b = 𝟙 _ :=
  funext fun i => Fin.cases (Category.comp_id (𝟙 ⦋0⦌))
    (fun i => show eqToHom (cellIndex_tail a b i).symm ≫ eqToHom (cellIndex_tail a b i) = 𝟙 _ from
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)) i

theorem zeroRowInv_comp_zeroRowHom (a b : SimplexCategory) :
    zeroRowInv n a b ≫ zeroRowHom n a b = 𝟙 _ :=
  funext fun i => Fin.cases (Category.comp_id (𝟙 ⦋0⦌))
    (fun i => show eqToHom (cellIndex_tail a b i) ≫ eqToHom (cellIndex_tail a b i).symm = 𝟙 _ from
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)) i

/-- A vertex of an index of cells, with the first entry apart. -/
theorem zeroRowInv_comp_vertex (a b : SimplexCategory) (v : Fin (a.len + 1)) :
    zeroRowInv n a b ≫ (cellIndexFunctor 1 (n + 2)).map
        (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v) (𝟙 b)) =
      (consFunctor (n + 1)).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v)
        (𝟙 (fun i => cellIndex n a b i.succ : Fin (n + 1) → SimplexCategory))) ≫
          relabelBack (cellIndex n a b) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (Category.id_comp (SimplexCategory.const ⦋0⦌ a v)).trans (Category.comp_id _).symm
  · refine Fin.cases ?_ (fun i => ?_) i
    · show 𝟙 b ≫ 𝟙 b = 𝟙 b ≫ 𝟙 b
      rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The degenerate objects of an index of cells, with the first entry apart. -/
theorem zeroRowInv_comp_const (a b : SimplexCategory) :
    zeroRowInv n a b ≫
        (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const b ⦋0⦌ 0)) ≫
          (simplexIndexIso n ⦋0⦌).hom =
      (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
        (toZero fun i : Fin (n + 1) => cellIndex n a b i.succ)) :=
  funext fun i => Fin.cases (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)
    (fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) i

end Index

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J)

/-- The tail of the index of cells. -/
abbrev alongTail (n : ℕ) (a b : SimplexCategoryᵒᵖ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op fun i : Fin (n + 1) => cellIndex n a.unop b.unop i.succ

/-- The rows of objects of the cells, read with the first entry apart. -/
abbrev alongRow (a b : SimplexCategoryᵒᵖ) :
    (((A.obj j).cells 1) _⦋0⦌).obj b ⟶
      (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj (alongTail n a b) :=
  (A.obj j).map (zeroRowInv n a.unop b.unop).op

/-- The cells, read with the first entry apart. -/
abbrev alongCell (a b : SimplexCategoryᵒᵖ) :
    (((A.obj j).cells 1).obj a).obj b ⟶
      (((splitFirst (n + 1)).obj (A.obj j)).obj a).obj (alongTail n a b) :=
  (A.obj j).map (relabelBack (cellIndex n a.unop b.unop)).op

/-- The labels as new objects. -/
abbrev alongObjects (a : SimplexCategoryᵒᵖ) :
    (vertexPower.obj a).obj (discrete.obj ((Q.obj j) _⦋0⦌)) ⟶ (vertexPower.obj a).obj (Q.obj j) :=
  (vertexPower.obj a).map (discreteVertexMap id)

theorem vertexLeg_comp_alongRow (a b : SimplexCategoryᵒᵖ) :
    ((vertexLeg ((A.obj j).cells 1)).app a).app b ≫ (vertexPower.obj a).map (alongRow j a b) =
      alongCell j a b ≫ vertexLegAt A j a (alongTail n a b) := by
  refine vertexPower.hom_ext fun v => ?_
  refine Eq.trans ?_ ((A.obj j).map_comp _ _)
  refine Eq.trans ((A.obj j).map_comp _ _).symm ?_
  exact congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
    (zeroRowInv_comp_vertex a.unop b.unop v)

theorem labelLeg_comp_alongRow (a b : SimplexCategoryᵒᵖ) :
    ((labelLeg (objectMark g j)).app a).app b ≫ (vertexPower.obj a).map (alongRow j a b) =
      alongObjects j a ≫ (vertexPower.obj a).map (markAt A g j (alongTail n a b)) := by
  refine vertexPower.hom_ext fun v => ?_
  refine congrArg (vertexPower.π a (discrete.obj ((Q.obj j) _⦋0⦌)) v ≫ ·)
    (hom_ext_discrete
      (φ := (discrete.map (↾objectMark g j) ≫ (pointsMap (((A.obj j).cells 1) _⦋0⦌)).app b) ≫
        alongRow j a b)
      (ψ := discreteVertexMap id ≫ markAt A g j (alongTail n a b)) fun q => ?_)
  show _ = (markAt A g j (alongTail n a b)).app (op ⦋0⦌) ((discreteVertexMap id).app (op ⦋0⦌) q)
  rw [discreteVertexMap_app_zero]
  refine (congrArg (fun y => ((A.obj j).map (zeroRowInv n a.unop b.unop).op).app (op ⦋0⦌)
    (((A.obj j).map ((cellIndexFunctor 1 (n + 2)).map
      (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const b.unop ⦋0⦌ 0))).op).app (op ⦋0⦌) y))
    (discreteVertexMap_app_zero id (objectMark g j q))).trans ?_
  refine ((congrArg (((A.obj j).map (zeroRowInv n a.unop b.unop).op).app (op ⦋0⦌))
    (map_app_map_app (A.obj j) _ _ _)).trans (map_app_map_app (A.obj j) _ _ _)).trans ?_
  exact congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌)
    ((g.app j).app (op ⦋0⦌) q)) (zeroRowInv_comp_const a.unop b.unop)

/-- The map at one level. -/
def repointedAlongAt (a b : SimplexCategoryᵒᵖ) :
    ((labelledPins (objectMark g j)).obj a).obj b ⟶
      ((((repointed A g).obj j).cells 1).obj a).obj b :=
  hoPullback.map (f := ((vertexLeg ((A.obj j).cells 1)).app a).app b)
    (g := ((labelLeg (objectMark g j)).app a).app b)
    (f' := vertexLegAt A j a (alongTail n a b))
    (g' := (vertexPower.obj a).map (markAt A g j (alongTail n a b)))
    (alongCell j a b) (alongObjects j a) ((vertexPower.obj a).map (alongRow j a b))
    (vertexLeg_comp_alongRow j a b) (labelLeg_comp_alongRow g j a b)

/-- A map of the diagram split in the first direction, at one object. -/
theorem uncurry_split_map {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    {k k' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (t : k ⟶ k') :
    (Functor.uncurry.obj (Functor.uncurry.obj (A ⋙ splitFirst (n + 1)))).map
        (Prod.mkHom (Prod.mkHom (𝟙 j) θ) t) =
      (A.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom θ.unop t.unop)).op := by
  simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Functor.comp_map,
    NatTrans.id_app]
  exact ((A.obj j).map_comp _ _).symm.trans (congrArg (fun s => (A.obj j).map (Quiver.Hom.op s))
    (funext fun i => Fin.cases (show 𝟙 _ ≫ θ.unop = θ.unop from Category.id_comp _)
      (fun i => show t.unop i ≫ 𝟙 _ = t.unop i from Category.comp_id _) i))

/-- A map of homotopy fibre products followed by a structure map. -/
theorem map_comp_hoPullbackFunctor_map {I : Type*} [Category I] {F G H : I ⥤ SSet.{u}}
    (f : F ⟶ H) (g : G ⟶ H) {i i' : I} (φ : i ⟶ i') {X P Z : SSet.{u}} {p : X ⟶ Z} {q : P ⟶ Z}
    {α : X ⟶ F.obj i} {β : P ⟶ G.obj i} {γ : Z ⟶ H.obj i} (h₁ : p ≫ γ = α ≫ f.app i)
    (h₂ : q ≫ γ = β ≫ g.app i) {α' : X ⟶ F.obj i'} {β' : P ⟶ G.obj i'} {γ' : Z ⟶ H.obj i'}
    (hα : α ≫ F.map φ = α') (hβ : β ≫ G.map φ = β') (hγ : γ ≫ H.map φ = γ')
    (h₁' : p ≫ γ' = α' ≫ f.app i') (h₂' : q ≫ γ' = β' ≫ g.app i') :
    hoPullback.map α β γ h₁ h₂ ≫ (hoPullbackFunctor f g).map φ =
      hoPullback.map α' β' γ' h₁' h₂' := by
  subst hα hβ hγ
  exact hoPullback.map_comp α β γ h₁ h₂ (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm
    (g.naturality φ).symm

section Natural

variable {a a' b b' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (χ : b ⟶ b')

/-- The later entries of a map of indices. -/
abbrev alongTailMap : alongTail n a b ⟶ alongTail n a' b' :=
  (Quiver.Hom.op (X := fun i : Fin (n + 1) => cellIndex n a'.unop b'.unop i.succ)
    (Y := fun i : Fin (n + 1) => cellIndex n a.unop b.unop i.succ)
    fun i => cellIndexMap n θ.unop χ.unop i.succ)

theorem alongCell_natural :
    (((A.obj j).cells 1).obj a).map χ ≫ (((A.obj j).cells 1).map θ).app b' ≫ alongCell j a' b' =
      alongCell j a b ≫ (A.obj j).map ((consFunctor (n + 1)).map
        (Prod.mkHom θ.unop (alongTailMap θ χ).unop)).op := by
  refine ((congrArg (_ ≫ ·) ((A.obj j).map_comp _ _).symm).trans
    ((A.obj j).map_comp _ _).symm).trans (Eq.trans ?_ ((A.obj j).map_comp _ _))
  refine congrArg (fun s => (A.obj j).map (Quiver.Hom.op s)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · show (𝟙 _ ≫ θ.unop) ≫ 𝟙 _ = θ.unop ≫ 𝟙 _
    rw [Category.id_comp]
  · refine Fin.cases ?_ (fun i => ?_) i
    · show (𝟙 _ ≫ 𝟙 _) ≫ χ.unop = χ.unop ≫ 𝟙 _
      simp
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

theorem alongRow_natural :
    (((A.obj j).cells 1) _⦋0⦌).map χ ≫ alongRow j a' b' =
      alongRow j a b ≫ ((zeroRow A).obj j).map (alongTailMap θ χ) := by
  refine ((A.obj j).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj j).map_comp _ _))
  refine congrArg (fun s => (A.obj j).map (Quiver.Hom.op s)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  · refine Fin.cases ?_ (fun i => ?_) i
    · show 𝟙 _ ≫ χ.unop = χ.unop ≫ 𝟙 _
      simp
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The map of the levels along a map of indices. -/
abbrev alongLevelMap : (((j, a), alongTail n a b) :
    (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((j, a'), alongTail n a' b') :=
  Prod.mkHom (Prod.mkHom (𝟙 j) θ) (alongTailMap θ χ)

theorem alongObjects_natural :
    ((vertexRows (discreteSpace ((Q.obj j) _⦋0⦌))).obj a).map χ ≫
        ((vertexRows (discreteSpace ((Q.obj j) _⦋0⦌))).map θ).app b' ≫ alongObjects j a' =
      alongObjects j a ≫
        (Functor.uncurry.obj (Functor.uncurry.obj
          ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)))).map (alongLevelMap j θ χ) := by
  refine vertexPower.hom_ext fun v => ?_
  refine Eq.trans ?_ (congrArg (alongObjects j a ≫ ·)
    (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) (𝟙 j) θ (alongTailMap θ χ) v)).symm
  refine congrArg (vertexPower.π a (discrete.obj ((Q.obj j) _⦋0⦌)) (θ.unop.toOrderHom v) ≫ ·)
    (a₁ := discreteVertexMap id) (a₂ := discreteVertexMap id ≫ Q.map (𝟙 j) ≫ 𝟙 _) ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

theorem alongRows_natural :
    ((vertexRows (((A.obj j).cells 1) _⦋0⦌)).obj a).map χ ≫
        ((vertexRows (((A.obj j).cells 1) _⦋0⦌)).map θ).app b' ≫
          (vertexPower.obj a').map (alongRow j a' b') =
      (vertexPower.obj a).map (alongRow j a b) ≫
        (Functor.uncurry.obj (Functor.uncurry.obj (zeroRow A ⋙ vertexPowers (n + 1)))).map
          (alongLevelMap j θ χ) := by
  refine vertexPower.hom_ext fun v => ?_
  refine Eq.trans ?_ (congrArg ((vertexPower.obj a).map (alongRow j a b) ≫ ·)
    (uncurry_vertexPowers_map_π (zeroRow A) (𝟙 j) θ (alongTailMap θ χ) v)).symm
  refine congrArg (vertexPower.π a _ (θ.unop.toOrderHom v) ≫ ·)
    (a₁ := (((A.obj j).cells 1) _⦋0⦌).map χ ≫ alongRow j a' b')
    (a₂ := alongRow j a b ≫ ((zeroRow A).map (𝟙 j)).app (alongTail n a b) ≫
      ((zeroRow A).obj j).map (alongTailMap θ χ)) ?_
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (alongRow_natural j θ χ).trans
    (congrArg (alongRow j a b ≫ ·) (Category.id_comp _).symm)

/-- The map is natural in both indices at once. -/
theorem repointedAlongAt_natural :
    ((labelledPins (objectMark g j)).obj a).map χ ≫
        ((labelledPins (objectMark g j)).map θ).app b' ≫ repointedAlongAt g j a' b' =
      repointedAlongAt g j a b ≫
        ((repointed A g).obj j).map (cellIndexMap n θ.unop χ.unop).op := by
  rw [repointed_map_eq]
  let Y := (A.obj j).cells 1
  let o := objectMark g j
  refine ((congrArg (((labelledPins o).obj a).map χ ≫ ·)
    (hoPullback.map_comp _ _ _
      (congrArg (fun t => t.app b') ((vertexLeg Y).naturality θ)).symm
      (congrArg (fun t => t.app b') ((labelLeg o).naturality θ)).symm
      (alongCell j a' b') (alongObjects j a') ((vertexPower.obj a').map (alongRow j a' b'))
      (vertexLeg_comp_alongRow j a' b') (labelLeg_comp_alongRow g j a' b'))).trans
    (hoPullback.map_comp _ _ _ (((vertexLeg Y).app a).naturality χ).symm
      (((labelLeg o).app a).naturality χ).symm _ _ _ _ _)).trans ?_
  exact (map_comp_hoPullbackFunctor_map (vertexLegs A) (markLegs A g)
    (i := ((j, a), alongTail n a b)) (i' := ((j, a'), alongTail n a' b'))
    (alongLevelMap j θ χ) (vertexLeg_comp_alongRow j a b) (labelLeg_comp_alongRow g j a b)
    ((congrArg (alongCell j a b ≫ ·) (uncurry_split_map j θ (alongTailMap θ χ))).trans
      (alongCell_natural j θ χ).symm)
    (alongObjects_natural j θ χ).symm (alongRows_natural j θ χ).symm _ _).symm

end Natural

/-- **Labelled pins as cells of the change of objects.** -/
def repointedAlongMap : labelledPins (objectMark g j) ⟶ ((repointed A g).obj j).cells 1 where
  app a :=
    { app := repointedAlongAt g j a
      naturality := fun _ b' χ =>
        (congrArg (((labelledPins (objectMark g j)).obj a).map χ ≫ ·)
          ((Category.id_comp (repointedAlongAt g j a b')).symm.trans (congrArg
            (fun t => NatTrans.app t b' ≫ repointedAlongAt g j a b')
            ((labelledPins (objectMark g j)).map_id a).symm))).trans
          (repointedAlongAt_natural g j (𝟙 a) χ) }
  naturality a _ θ := NatTrans.ext (funext fun b =>
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _)
      (((labelledPins (objectMark g j)).obj a).map_id b).symm)).trans
      (repointedAlongAt_natural g j θ (𝟙 b)))

variable {a b : ℕ} (e : ((((labelledPins (objectMark g j)) _⦋a⦌) _⦋b⦌)) _⦋0⦌)

/-- The image of a labelled pin. -/
abbrev alongPoint : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  (((repointedAlongMap g j).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) e

/-- **The new objects of the image are the labels.** -/
theorem repointedObject_repointedAlongMap (v : Fin (a + 1)) :
    repointedObject (alongPoint g j e) v = labelsOf e v := by
  refine (congrArg (fun y => (vertexPower.π (op ⦋a⦌) (Q.obj j) v).app (op ⦋0⦌) y)
    (congrArg (fun t => t.app (op ⦋0⦌) e) (hoPullback.map_snd _ _ _
      (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
      (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌))))).trans ?_
  exact discreteVertexMap_app_zero id _

/-- **The image reads back as the pin with its labels.** -/
theorem repointedPin_repointedAlongMap :
    repointedPin (alongPoint g j e) =
      (((labelsToMarks (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) e := by
  let Y := (A.obj j).cells 1
  let F := ((vertexLeg Y).app (op ⦋a⦌)).app (op ⦋b⦌)
  let M := ((markLeg Y).app (op ⦋a⦌)).app (op ⦋b⦌)
  let L := ((labelLeg (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌)
  let α : (Y _⦋a⦌) _⦋b⦌ ⟶ _ := 𝟙 _
  let γ : ((vertexRows (Y _⦋0⦌)) _⦋a⦌) _⦋b⦌ ⟶ _ := 𝟙 _
  have ef : F ≫ γ = α ≫ F := (Category.comp_id _).trans (Category.id_comp _).symm
  have eg : L ≫ γ = ((labelRows (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫ M :=
    Category.comp_id _
  let φ : hoPullback F L ⟶ hoPullback F M := hoPullback.map α _ γ ef eg
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_)
    ((SSet.yonedaEquiv_comp (SSet.const e) φ).trans
      (congrArg (φ.app (op ⦋0⦌)) (SSet.yonedaEquiv_const e)))
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (hoPullback.mk_fst _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc (SSet.const e : Δ[0] ⟶ hoPullback F L) φ _).trans
      ((congrArg ((SSet.const e : Δ[0] ⟶ hoPullback F L) ≫ ·)
        ((hoPullback.map_fst α _ γ ef eg).trans (Category.comp_id _))).trans
          (SSet.const_comp _ _))).symm
    refine congrArg SSet.const ((repointedCell_eq _).trans ?_)
    refine (congrArg (((A.obj j).map (relabelFirst (n + 1) (cellIndex n ⦋a⦌ ⦋b⦌)).op).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) e) (hoPullback.map_fst _ _ _
        (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
        (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌))))).trans ?_
    refine (map_app_map_app (A.obj j) _ _ _).trans ?_
    rw [relabelFirst_comp_relabelBack, op_id, CategoryTheory.Functor.map_id]
    rfl
  · refine (hoPullback.mk_snd _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc (SSet.const e : Δ[0] ⟶ hoPullback F L) φ _).trans
      ((congrArg ((SSet.const e : Δ[0] ⟶ hoPullback F L) ≫ ·)
        (hoPullback.map_snd α _ γ ef eg)).trans (SSet.const_comp _ _))).symm
    refine vertexPower.hom_ext fun v => (vertexPower.lift_π _ _).trans ?_
    rw [repointedObject_repointedAlongMap]
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    rfl
  · refine (hoPullback.mk_path _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc (SSet.const e : Δ[0] ⟶ hoPullback F L) φ _).trans
      (congrArg ((SSet.const e : Δ[0] ⟶ hoPullback F L) ≫ ·)
        ((hoPullback.map_path α _ γ ef eg).trans ((congrArg (hoPullback.path F L ≫ ·)
          ((ihom Δ[1]).map_id _)).trans (Category.comp_id _))))).symm
    refine (congrArg (· ≫ _)
      (SSet.const_comp e (repointedAlongAt g j (op ⦋a⦌) (op ⦋b⦌))).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (SSet.const e ≫ ·) ?_))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hoPullback.map_path _ _ _
      (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
      (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌))))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine (congrArg (fun t => _ ≫ (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map t))
      (((A.obj j).map_comp _ _).symm.trans ((congrArg (fun s => (A.obj j).map (Quiver.Hom.op s))
        (zeroRowHom_comp_zeroRowInv ⦋a⦌ ⦋b⦌)).trans ((A.obj j).map_id _)))).trans ?_
    exact (congrArg (hoPullback.path F L ≫ ·) ((congrArg (ihom Δ[1]).map
      ((vertexPower.obj (op ⦋a⦌)).map_id _)).trans ((ihom Δ[1]).map_id _))).trans
        (Category.comp_id _)

section Components

variable (a b : ℕ)

/-- The cell of the image, as a map. -/
theorem repointedAlongMap_repointedι :
    ((repointedAlongMap g j).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        ((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌)) =
      ((labelsToMarks (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        ((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) := by
  let Y := (A.obj j).cells 1
  refine Eq.trans ?_ (hoPullback.map_fst (𝟙 ((Y _⦋a⦌) _⦋b⦌))
    (((labelRows (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (𝟙 (((vertexRows (Y _⦋0⦌)) _⦋a⦌) _⦋b⦌))
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).symm
  refine (congrArg (((repointedAlongMap g j).app (op ⦋a⦌)).app (op ⦋b⦌) ≫ ·)
    (repointedι_app_app A g j _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (hoPullback.map_fst _ _ _
    (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
    (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌)))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·) ?_)
  refine ((A.obj j).map_comp _ _).symm.trans ?_
  exact (congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
    (relabelFirst_comp_relabelBack (cellIndex n ⦋a⦌ ⦋b⦌))).trans ((A.obj j).map_id _)

/-- The new object of the image at a vertex, as a map. -/
theorem repointedAlongMap_repointedObjectMap (v : Fin (a + 1)) :
    ((repointedAlongMap g j).app (op ⦋a⦌)).app (op ⦋b⦌) ≫ repointedObjectMap v =
      ((labelsLeg (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        vertexPower.π (op ⦋a⦌) (discrete.obj ((Q.obj j) _⦋0⦌)) v ≫ discreteVertexMap id :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd _ _ _
    (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
    (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌)))).trans
      ((Category.assoc _ _ _).trans (congrArg (hoPullback.snd _ _ ≫ ·) rfl)))

/-- The pins of the image at a vertex, as a map. -/
theorem repointedAlongMap_repointedPinsMap (v : Fin (a + 1)) :
    ((repointedAlongMap g j).app (op ⦋a⦌)).app (op ⦋b⦌) ≫ repointedPinsMap v =
      ((labelsToMarks (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        pinsApp (op ⦋a⦌) (op ⦋b⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) := by
  let A₀ : SSet.{u} := (((A.obj j).cells 1) _⦋0⦌) _⦋b⦌
  let F := ((vertexLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)
  let L := ((labelLeg (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌)
  let M := ((markLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)
  let F' := vertexLegAt A j (op ⦋a⦌) (alongTail n (op ⦋a⦌) (op ⦋b⦌))
  let G' := (vertexPower.obj (op ⦋a⦌)).map (markAt A g j (alongTail n (op ⦋a⦌) (op ⦋b⦌)))
  let R := alongRow j (A := A) (op ⦋a⦌) (op ⦋b⦌)
  let π₀ := vertexPower.π (op ⦋a⦌) A₀ v
  let π₁ := vertexPower.π (op ⦋a⦌)
    ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj (alongTail n (op ⦋a⦌) (op ⦋b⦌))) v
  have hR : R ≫ zeroRowMap j ⦋a⦌ ⦋b⦌ = 𝟙 A₀ :=
    ((A.obj j).map_comp _ _).symm.trans ((congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
      (zeroRowHom_comp_zeroRowInv ⦋a⦌ ⦋b⦌)).trans ((A.obj j).map_id _))
  have h₁ : (repointedAlongAt g j (op ⦋a⦌) (op ⦋b⦌) :
        hoPullback F L ⟶ hoPullback F' G') ≫ hoPullback.path F' G' =
      hoPullback.path F L ≫ (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map R) :=
    hoPullback.map_path _ _ _ (vertexLeg_comp_alongRow j (op ⦋a⦌) (op ⦋b⦌))
      (labelLeg_comp_alongRow g j (op ⦋a⦌) (op ⦋b⦌))
  have h₂ : (((labelsToMarks (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) :
        hoPullback F L ⟶ hoPullback F M) ≫ hoPullback.path F M = hoPullback.path F L :=
    (hoPullback.map_path (f := F) (g := L) (f' := F) (g' := M) (𝟙 _)
      (((labelRows (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌)) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).trans
        ((congrArg (hoPullback.path F L ≫ ·) ((ihom Δ[1]).map_id _)).trans (Category.comp_id _))
  have h₃ : (vertexPower.obj (op ⦋a⦌)).map R ≫ π₁ ≫ zeroRowMap j ⦋a⦌ ⦋b⦌ = π₀ := by
    refine Eq.trans (b := π₀ ≫ R ≫ zeroRowMap j ⦋a⦌ ⦋b⦌) rfl ?_
    exact (congrArg (π₀ ≫ ·) hR).trans (Category.comp_id _)
  show (repointedAlongAt g j (op ⦋a⦌) (op ⦋b⦌) : hoPullback F L ⟶ hoPullback F' G') ≫
      hoPullback.path F' G' ≫ (ihom Δ[1]).map (π₁ ≫ zeroRowMap j ⦋a⦌ ⦋b⦌) =
    (((labelsToMarks (objectMark g j)).app (op ⦋a⦌)).app (op ⦋b⦌) :
        hoPullback F L ⟶ hoPullback F M) ≫ hoPullback.path F M ≫ (ihom Δ[1]).map π₀
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (hoPullback.path F L ≫ ·)
      (((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map h₃)))))).trans
        ((congrArg (· ≫ (ihom Δ[1]).map π₀) h₂).symm.trans (Category.assoc _ _ _))

end Components

variable {g j}

/-- A vertex of a change of objects is its pinned cell and its new objects. -/
theorem repointedPin_ext {z z' : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌}
    (h : repointedPin z = repointedPin z')
    (hobj : ∀ v, repointedObject z v = repointedObject z' v) : z = z' := by
  have h' := SSet.yonedaEquiv.injective h
  let W := (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap (A := A) j ⦋a⦌ ⦋b⦌)
  have hW : W ≫ (vertexPower.obj (op ⦋a⦌)).map (alongRow j (op ⦋a⦌) (op ⦋b⦌)) = 𝟙 _ :=
    ((vertexPower.obj (op ⦋a⦌)).map_comp _ _).symm.trans
      ((congrArg (vertexPower.obj (op ⦋a⦌)).map (((A.obj j).map_comp _ _).symm.trans
        ((congrArg (fun s => (A.obj j).map (Quiver.Hom.op s))
          (zeroRowInv_comp_zeroRowHom ⦋a⦌ ⦋b⦌)).trans ((A.obj j).map_id _)))).trans
            ((vertexPower.obj _).map_id _))
  show repointedPoint z = repointedPoint z'
  refine eq_of_const_eq (hoPullback.hom_ext ?_ ?_ ?_)
  · have hc : repointedCell z = repointedCell z' := by
      have h₂ := congrArg (· ≫ hoPullback.fst _ _) h'
      simp only [hoPullback.mk_fst] at h₂
      exact (SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h₂).trans (SSet.yonedaEquiv_const _))
    rw [repointedCell_eq, repointedCell_eq] at hc
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    have h₂ := congrArg
      (((A.obj j).map (relabelBack (cellIndex n ⦋a⦌ ⦋b⦌)).op).app (op ⦋0⦌)) hc
    rw [map_app_map_app, map_app_map_app, relabelBack_comp_relabelFirst, op_id,
      CategoryTheory.Functor.map_id] at h₂
    exact h₂
  · refine vertexPower.hom_ext fun v => ?_
    exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans ((congrArg SSet.const
      (hobj v)).trans (((Category.assoc _ _ _).trans (SSet.const_comp _ _)).symm)))
  · have h₂ := congrArg (· ≫ hoPullback.path _ _ ≫
      (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map (alongRow j (op ⦋a⦌) (op ⦋b⦌)))) h'
    simp only [hoPullback.mk_path_assoc, repointedPathMap, Category.assoc] at h₂
    rw [← CategoryTheory.Functor.map_comp, hW, CategoryTheory.Functor.map_id] at h₂
    simpa using h₂

/-- **The map is onto on vertices of every level.** -/
theorem exists_repointedAlongMap_eq
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ∃ e, alongPoint g j e = z := by
  obtain ⟨e, he, hl⟩ := exists_labelled (o := objectMark g j) (repointedPin z)
    (repointedObject z) fun v => by
      refine (congrFun ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _))) v).trans ?_
      rfl
  exact ⟨e, repointedPin_ext ((repointedPin_repointedAlongMap g j e).trans he)
    fun v => (repointedObject_repointedAlongMap g j e v).trans (congrFun hl v)⟩

end BraidedDualizability.FramedPart
