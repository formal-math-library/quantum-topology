/-
Spaces of arrows inside changes of objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedHom
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedReading

/-!
# Spaces of arrows inside a change of objects

The cells of a change of objects with given new objects at the two ends of the first direction
are, naturally in the later directions, the cells of the space of arrows between the images of
those objects.

## Main definitions and results

* `BraidedDualizability.FramedPart.repointedArrow`: the map.
* `BraidedDualizability.FramedPart.exists_repointedArrow_eq`: every cell is an image.
* `BraidedDualizability.FramedPart.repointedPin_repointedArrow`: the pinned cell of an image.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.Algebras BraidedDualizability.Reading

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (q : Fin 2 → (Q.obj j) _⦋0⦌)

/-- The object under a new object. -/
abbrev markedEnd (q₀ : (Q.obj j) _⦋0⦌) : (A.obj j).Obj :=
  markObj (A.obj j) (objectMark g j q₀)

/-- The mark of the image of a new object is its degenerate object. -/
theorem markAt_apply (q₀ : (Q.obj j) _⦋0⦌) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (markAt A g j k).app (op ⦋0⦌) q₀ =
      ((A.obj j).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
        (markedEnd g j q₀) := by
  refine Eq.symm ?_
  refine (congrArg (fun a =>
      ((A.obj j).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))).op).app
    (op ⦋0⦌) a) (map_app_map_app (A.obj j) _ _ _)).trans ?_
  refine (map_app_map_app (A.obj j) _ _ _).trans ?_
  refine Eq.symm (congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌)
    ((g.app j).app (op ⦋0⦌) q₀)) ?_)
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

/-- The mark of the object under a new object. -/
theorem levelObject_markedEnd (q₀ : (Q.obj j) _⦋0⦌) :
    levelObject (markedEnd g j q₀) = objectMark g j q₀ :=
  (map_app_map_app (A.obj j) _ _ _).trans
    ((congrArg (fun u => ((A.obj j).map (Quiver.Hom.op u)).app (op ⦋0⦌) (objectMark g j q₀))
      (markIndex_hom_ext _ (𝟙 ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))))).trans
      (congrArg (fun u => u.app (op ⦋0⦌) (objectMark g j q₀)) ((A.obj j).map_id _)))

/-- A pair of levels of objects, as a family over the two vertices of an edge. -/
abbrev pairFamily (Y : SSet.{u}) : Y ⊗ Y ⟶ (vertexPower.obj (op ⦋1⦌)).obj Y :=
  vertexPower.lift (op ⦋1⦌) fun v : Fin 2 => ![fst Y Y, snd Y Y] v

variable (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)

/-- The arrows between the images of two new objects, inside the change of objects. -/
def repointedArrow :
    ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).obj k ⟶
      (((repointedLevels A g).obj j).obj (op ⦋1⦌)).obj k :=
  hoPullback.map (f' := vertexLegAt A j (op ⦋1⦌) k)
    (g' := (vertexPower.obj (op ⦋1⦌)).map (markAt A g j k)) (𝟙 _)
    (vertexPower.lift (op ⦋1⦌) fun v => SSet.const (q v)) (pairFamily _)
    (by
      refine vertexPower.hom_ext fun (v : Fin 2) => ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ vertexPower.π (op ⦋1⦌) _ v) (Category.id_comp _).symm)
      fin_cases v
      · exact lift_fst (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
          (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)
      · exact lift_snd (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
          (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k))
    (by
      refine vertexPower.hom_ext fun (v : Fin 2) => ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (vertexPower.lift (op ⦋1⦌) (fun v => SSet.const (q v)) ≫ ·)
        (vertexPower.map_π (a := op ⦋1⦌) (markAt A g j k) v)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ markAt A g j k) (vertexPower.lift_π (a := op ⦋1⦌) _ v).symm)
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      fin_cases v
      · exact (lift_fst ((((A.obj j).objPoint (markedEnd g j (q 0)))).app k)
          ((((A.obj j).objPoint (markedEnd g j (q 1)))).app k)).trans
            (congrArg SSet.const (markAt_apply g j (q 0) k).symm)
      · exact (lift_snd ((((A.obj j).objPoint (markedEnd g j (q 0)))).app k)
          ((((A.obj j).objPoint (markedEnd g j (q 1)))).app k)).trans
            (congrArg SSet.const (markAt_apply g j (q 1) k).symm))

/-- The arrows sit in the change of objects naturally in the later directions. -/
theorem repointedArrow_naturality {k' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (φ : k ⟶ k') :
    repointedArrow g j q k ≫ (((repointedLevels A g).obj j).obj (op ⦋1⦌)).map φ =
      ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).map φ ≫
        repointedArrow g j q k' := by
  let H := (A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))
  let L := ((repointedLevels A g).obj j).obj (op ⦋1⦌)
  have hv := ((vertexLegs A).naturality (Prod.mkHom (𝟙 (j, op ⦋1⦌)) φ)).symm
  have hm := ((markLegs A g).naturality (Prod.mkHom (𝟙 (j, op ⦋1⦌)) φ)).symm
  have n₁ : L.map φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫
      (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋1⦌)).map φ :=
    (hoPullback.map_fst _ _ _ hv hm).trans
      (congrArg (_ ≫ ·) (uncurry_map_later (A ⋙ splitFirst (n + 1)) j (op ⦋1⦌) φ))
  have n₂ : L.map φ ≫ hoPullback.snd _ _ = hoPullback.snd _ _ :=
    (hoPullback.map_snd _ _ _ hv hm).trans ((congrArg (_ ≫ ·)
      (uncurry_map_later ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)) j (op ⦋1⦌) φ)).trans
        ((congrArg (_ ≫ ·) ((vertexPower.obj (op ⦋1⦌)).map_id (Q.obj j))).trans
            (Category.comp_id _)))
  have n₃ : L.map φ ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫ (ihom Δ[1]).map
      ((vertexPower.obj (op ⦋1⦌)).map
        ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).map φ)) :=
    (hoPullback.map_path _ _ _ hv hm).trans (congrArg (fun t => _ ≫ (ihom Δ[1]).map t)
      (uncurry_map_later (zeroRow A ⋙ vertexPowers (n + 1)) j (op ⦋1⦌) φ))
  have hl := ((lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality φ).symm
  have hr := ((lift ((A.obj j).objPoint (markedEnd g j (q 0)))
    ((A.obj j).objPoint (markedEnd g j (q 1)))).naturality φ).symm
  have r₁ : ∀ k, repointedArrow g j q k ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ 𝟙 _ :=
    fun k => hoPullback.map_fst _ _ _ _ _
  have r₂ : ∀ k, repointedArrow g j q k ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ≫
      vertexPower.lift (op ⦋1⦌) fun v => SSet.const (q v) :=
    fun k => hoPullback.map_snd _ _ _ _ _
  have r₃ : ∀ k, repointedArrow g j q k ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫
      (ihom Δ[1]).map (pairFamily _) :=
    fun k => hoPullback.map_path _ _ _ _ _
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (r₁ k))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (r₁ k'))).symm
    refine ((congrArg (· ≫ _) (Category.comp_id _)).trans ?_)
    refine Eq.trans ?_ (congrArg (H.map φ ≫ ·) (Category.comp_id _)).symm
    exact (hoPullback.map_fst _ _ _ hl hr).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₂).trans ((r₂ k).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (r₂ k'))).symm
    exact ((congrArg (· ≫ _)
        ((hoPullback.map_snd _ _ _ hl hr).trans (Category.comp_id _))).symm.trans
      (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₃).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (r₃ k))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (r₃ k'))).symm
    refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (hoPullback.map_path _ _ _ hl hr)).symm.trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)).symm
    refine congrArg (fun t => _ ≫ (ihom Δ[1]).map t) (vertexPower.hom_ext fun (v : Fin 2) => ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (pairFamily ((A.obj j).curry _⦋0⦌.obj k) ≫ ·)
      (vertexPower.map_π (a := op ⦋1⦌)
        ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).map φ) v)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).symm
    fin_cases v
    · exact (tensorHom_fst _ _).symm
    · exact (tensorHom_snd _ _).symm

/-- The naturality at a vertex. -/
theorem repointedArrow_map {k' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (φ : k ⟶ k')
    (r : (((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).obj k) _⦋0⦌) :
    ((((repointedLevels A g).obj j).obj (op ⦋1⦌)).map φ).app (op ⦋0⦌)
        ((repointedArrow g j q k).app (op ⦋0⦌) r) =
      (repointedArrow g j q k').app (op ⦋0⦌)
        ((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).map φ).app (op ⦋0⦌) r) :=
  congrArg (fun t => t.app (op ⦋0⦌) r) (repointedArrow_naturality g j q k φ)

/-- A family over the two vertices of an edge, as a pair. -/
abbrev familyPair (Y : SSet.{u}) : (vertexPower.obj (op ⦋1⦌)).obj Y ⟶ Y ⊗ Y :=
  lift (vertexPower.π (op ⦋1⦌) Y (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) Y (1 : Fin 2))

/-- The pair of the ends of a cell is that of its vertices. -/
theorem ends_eq_familyPair :
    (lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
      vertexLegAt A j (op ⦋1⦌) k ≫ familyPair _ := by
  let Z := (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj k
  have h : ∀ v : Fin 2, vertexLegAt A j (op ⦋1⦌) k ≫ vertexPower.π (op ⦋1⦌) Z v =
      ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k :=
    fun v => vertexPower.lift_π (a := op ⦋1⦌) _ v
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
      (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (vertexLegAt A j (op ⦋1⦌) k ≫ ·)
        (lift_fst (vertexPower.π (op ⦋1⦌) Z (0 : Fin 2))
      (vertexPower.π (op ⦋1⦌) Z (1 : Fin 2)))).trans (h 0)
  · refine (lift_snd (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
      (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (vertexLegAt A j (op ⦋1⦌) k ≫ ·)
        (lift_snd (vertexPower.π (op ⦋1⦌) Z (0 : Fin 2))
      (vertexPower.π (op ⦋1⦌) Z (1 : Fin 2)))).trans (h 1)

/-- The pair of the degenerate images of two new objects. -/
theorem objPoints_eq_familyPair :
    (lift ((A.obj j).objPoint (markedEnd g j (q 0)))
      ((A.obj j).objPoint (markedEnd g j (q 1)))).app k =
      vertexPower.lift (op ⦋1⦌) (fun v => (SSet.const (q v) : Δ[0] ⟶ Q.obj j)) ≫
        (vertexPower.obj (op ⦋1⦌)).map (markAt A g j k) ≫ familyPair _ := by
  have h : ∀ v : Fin 2, vertexPower.lift (op ⦋1⦌) (fun v => (SSet.const (q v) : Δ[0] ⟶ Q.obj j)) ≫
      (vertexPower.obj (op ⦋1⦌)).map (markAt A g j k) ≫ vertexPower.π (op ⦋1⦌) _ v =
        SSet.const (((A.obj j).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))).op).app
          (op ⦋0⦌) (markedEnd g j (q v))) := fun v => by
    refine (congrArg (vertexPower.lift (op ⦋1⦌) (fun v => (SSet.const (q v) : Δ[0] ⟶ Q.obj j)) ≫ ·)
      (vertexPower.map_π (a := op ⦋1⦌) (markAt A g j k) v)).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ markAt A g j k) (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans ?_)
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (markAt_apply g j (q v) k))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst (((A.obj j).objPoint (markedEnd g j (q 0))).app k)
      (((A.obj j).objPoint (markedEnd g j (q 1))).app k)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (lift_fst _ _)))).trans (h 0)))
  · refine (lift_snd (((A.obj j).objPoint (markedEnd g j (q 0))).app k)
      (((A.obj j).objPoint (markedEnd g j (q 1))).app k)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (lift_snd _ _)))).trans (h 1)))

/-- Every cell of a change of objects is an arrow between the images of its new objects. -/
theorem exists_repointedArrow_eq (z : ((((repointedLevels A g).obj j).obj (op ⦋1⦌)).obj k) _⦋0⦌)
    (hq : ∀ v : Fin 2, (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) (Q.obj j) v).app (op ⦋0⦌)
      (show (hoPullback (vertexLegAt A j (op ⦋1⦌) k)
        ((vertexPower.obj (op ⦋1⦌)).map (markAt A g j k))) _⦋0⦌ from z) = q v) :
    ∃ r, (repointedArrow g j q k).app (op ⦋0⦌) r = z := by
  let f := vertexLegAt A j (op ⦋1⦌) k
  let f' := (vertexPower.obj (op ⦋1⦌)).map (markAt A g j k)
  let Z := (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj k
  let δ : (vertexPower.obj (op ⦋1⦌)).obj Z ⟶ Z ⊗ Z := familyPair Z
  have hδ : δ ≫ pairFamily Z = 𝟙 _ := vertexPower.hom_ext fun (v : Fin 2) => by
    refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    fin_cases v
    · exact lift_fst (vertexPower.π (op ⦋1⦌) Z (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) Z (1 : Fin 2))
    · exact lift_snd (vertexPower.π (op ⦋1⦌) Z (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) Z (1 : Fin 2))
  let z' : Δ[0] ⟶ hoPullback f f' := SSet.const z
  have ev : ∀ i, (z' ≫ hoPullback.path f f' ≫ (ihom Δ[1]).map δ) ≫ pathSpace.ev (Z ⊗ Z) i =
      z' ≫ (hoPullback.path f f' ≫ pathSpace.ev _ i) ≫ δ := fun i => by
    refine (Category.assoc _ _ _).trans (congrArg (z' ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (hoPullback.path f f' ≫ ·)
      (pathSpace.map_ev δ i)).trans (Category.assoc _ _ _).symm)
  have hz : z' ≫ hoPullback.snd f f' = vertexPower.lift (op ⦋1⦌) fun v => SSet.const (q v) :=
    vertexPower.hom_ext fun (v : Fin 2) => by
      refine Eq.trans ?_ (vertexPower.lift_π (a := op ⦋1⦌) _ v).symm
      exact (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const (hq v)))
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (z' ≫ hoPullback.fst f f') (𝟙 _)
    (z' ≫ hoPullback.path f f' ≫ (ihom Δ[1]).map δ) ?_ ?_), ?_⟩
  · refine Eq.trans ?_ (ev 0).symm
    refine Eq.trans ?_ (congrArg (z' ≫ ·) (((hoPullback.condition₀ f f') =≫ δ).trans
      (Category.assoc _ _ _)))
    refine (Category.assoc _ _ _).trans
        (congrArg (z' ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact congrArg (hoPullback.fst f f' ≫ ·) (ends_eq_familyPair j k)
  · refine Eq.trans ?_ (ev 1).symm
    refine Eq.trans ?_ (congrArg (z' ≫ ·) (((hoPullback.condition₁ f f') =≫ δ).trans
      (Category.assoc _ _ _)))
    refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg (z' ≫ ·) (Category.assoc _ _ _).symm))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ f' ≫ δ) hz).symm
    exact objPoints_eq_familyPair g j q k
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_const z)
    refine congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_)
    · refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans ?_)
      exact ((hoPullback.mk_fst_assoc _ _ _ _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (z' ≫ ·) (Category.comp_id _))
    · refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans ?_)
      refine ((hoPullback.mk_snd_assoc _ _ _ _ _ _).trans (Category.id_comp _)).trans ?_
      exact hz.symm
    · refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans ?_)
      refine (hoPullback.mk_path_assoc _ _ _ _ _ _).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (z' ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (hoPullback.path f f' ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
          ((congrArg (ihom Δ[1]).map hδ).trans ((ihom Δ[1]).map_id _))))))).trans ?_
      exact congrArg (z' ≫ ·) (Category.comp_id _)

/-- The cell under an arrow of a change of objects is that of the arrow. -/
theorem repointedι_repointedArrow
    (r : (((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).obj k) _⦋0⦌) :
    (((repointedι A g).app j).app (op ((consFunctor (n + 1)).obj (⦋1⦌, k.unop)))).app (op ⦋0⦌)
        ((repointedArrow g j q k).app (op ⦋0⦌) r) =
      ((TensorCat.TCPresentation.homSpaceArrow (A.obj j) _ _).app k).app (op ⦋0⦌) r := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) ((repointedArrow g j q k).app (op ⦋0⦌) r))
    (repointedι_app_app A g j (op ((consFunctor (n + 1)).obj (⦋1⦌, k.unop))))).trans ?_
  have e : relabelFirst (n + 1) ((consFunctor (n + 1)).obj (⦋1⦌, k.unop)) = 𝟙 _ :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h₁ : (hoPullback.fst (vertexLegAt A j (op ⦋1⦌) k)
      ((vertexPower.obj (op ⦋1⦌)).map (markAt A g j k))).app (op ⦋0⦌)
        ((repointedArrow g j q k).app (op ⦋0⦌) r) =
      ((TensorCat.TCPresentation.homSpaceArrow (A.obj j) _ _).app k).app (op ⦋0⦌) r :=
    congrArg (fun t => t.app (op ⦋0⦌) r) ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  refine (congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) _) e).trans ?_
  refine Eq.trans ?_ h₁
  exact (congrArg (fun t : (A.obj j).obj (op ((consFunctor (n + 1)).obj (⦋1⦌, k.unop))) ⟶ _ =>
    t.app (op ⦋0⦌) ((hoPullback.fst (vertexLegAt A j (op ⦋1⦌) k)
      ((vertexPower.obj (op ⦋1⦌)).map (markAt A g j k))).app (op ⦋0⦌)
        ((repointedArrow g j q k).app (op ⦋0⦌) r)))
    ((A.obj j).map_id (op ((consFunctor (n + 1)).obj (⦋1⦌, k.unop))))).trans rfl

/-- The index of the 2-cells, after the first. -/
abbrev squareTail (n : ℕ) : Fin (n + 1) → SimplexCategory :=
  fun i => cellIndex n ⦋1⦌ ⦋1⦌ i.succ

/-- Its identification with the index of arrows between arrows. -/
abbrev squareTailHom (n : ℕ) :
    squareTail n ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  fun i => Fin.cases (𝟙 _) (fun _ => SimplexCategory.const _ _ 0) i

/-- The new object at an end of an arrow. -/
theorem repointedObject_repointedArrow
    (s : (((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).obj
      (op (squareTail n))) _⦋0⦌) (v : Fin 2) :
    repointedObject (g := g) (a := 1) (b := 1) (j := j)
      ((repointedArrow g j q (op (squareTail n))).app (op ⦋0⦌) s) v = q v := by
  unfold repointedObject
  have h : repointedArrow g j q (op (squareTail n)) ≫ hoPullback.snd _ _ =
      hoPullback.snd _ _ ≫ vertexPower.lift (op ⦋1⦌) fun v => SSet.const (q v) :=
    hoPullback.map_snd _ _ _ _ _
  refine (congrArg (fun t => t.app (op ⦋0⦌) s) (?_ : repointedArrow g j q (op (squareTail n)) ≫
    hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) (Q.obj j) v =
      hoPullback.snd _ _ ≫ SSet.const (q v))).trans ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))
  · exact congrArg (fun t : _ ⟶ Q.obj j => t.app (op ⦋0⦌) s)
      (SSet.comp_const (hoPullback.snd _ _) (q v)) |>.trans (by simp; rfl)

/-- The relabelling of the tail of the index of 2-cells, on the objects. -/
theorem map_squareTailHom_comp_zeroRowMap :
    ((A.obj j).curry _⦋0⦌).map (squareTailHom n).op ≫ zeroRowMap j ⦋1⦌ ⦋1⦌ =
      (cellsLevel (A.obj j) (op ⦋0⦌)).app (op ⦋1⦌) := by
  refine ((A.obj j).map_comp _ _).symm.trans ?_
  refine congrArg (A.obj j).map (Quiver.Hom.unop_inj ?_)
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

/-- The relabelling of the tail of the index of 2-cells, on the cells. -/
theorem map_squareTailHom_comp_relabel :
    ((A.obj j).curry _⦋1⦌).map (squareTailHom n).op ≫
        (A.obj j).map (relabelFirst (n + 1) (cellIndex n ⦋1⦌ ⦋1⦌)).op =
      (cellsLevel (A.obj j) (op ⦋1⦌)).app (op ⦋1⦌) := by
  refine ((A.obj j).map_comp _ _).symm.trans ?_
  refine congrArg (A.obj j).map (Quiver.Hom.unop_inj ?_)
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _

variable (s : ((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).zeroSlice)
  _⦋1⦌) _⦋0⦌)

/-- An arrow between arrows, inside the change of objects. -/
abbrev repointedSquare : (((repointed A g).obj j).obj (op (cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌ :=
  (repointedArrow g j q (op (squareTail n))).app (op ⦋0⦌)
    ((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).map
      (squareTailHom n).op).app (op ⦋0⦌) s)

/-- The pinned cell of an arrow is its pinned cell. -/
theorem repointedPin_repointedArrow :
    repointedPin (g := g) (a := 1) (b := 1) (j := j) (repointedSquare g j q s) =
      (((pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1))).app (op ⦋1⦌))).app (op ⦋0⦌)
        s := by
  refine Eq.trans (congrArg SSet.yonedaEquiv (a₂ := SSet.const s ≫
    (pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1))).app (op ⦋1⦌)) ?_)
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const s)))
  let H := (A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))
  let t := H.map (squareTailHom n).op
  have hs : (SSet.const (repointedPoint (repointedSquare g j q s)) : Δ[0] ⟶ _) =
      (SSet.const s ≫ t ≫ repointedArrow g j q (op (squareTail n)) :) :=
    (SSet.const_comp s (t ≫ repointedArrow g j q (op (squareTail n)))).symm
  let f₀ := (lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (placeIndex n (op ⦋1⦌))
  let g₀ := (lift ((A.obj j).objPoint (markedEnd g j (q 0)))
    ((A.obj j).objPoint (markedEnd g j (q 1)))).app (placeIndex n (op ⦋1⦌))
  have p₁ : (pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1))).app (op ⦋1⦌) ≫
      hoPullback.fst _ _ = hoPullback.fst f₀ g₀ ≫ (cellsLevel (A.obj j) (op ⦋1⦌)).app (op ⦋1⦌) :=
    hoPullback.map_fst _ _ _ (NatTrans.congr_app (ends_comp_endsBack _) _)
      (NatTrans.congr_app (objPoints_comp_endsBack _ _ _) _)
  have p₂ : (pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1))).app (op ⦋1⦌) ≫
      hoPullback.snd _ _ = hoPullback.snd f₀ g₀ ≫ (marksPoint (A.obj j) (a := 1)
        ![levelObject (markedEnd g j (q 0)), levelObject (markedEnd g j (q 1))]).app (op ⦋1⦌) :=
    hoPullback.map_snd _ _ _ (NatTrans.congr_app (ends_comp_endsBack _) _)
      (NatTrans.congr_app (objPoints_comp_endsBack _ _ _) _)
  have p₃ : (pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1))).app (op ⦋1⦌) ≫
      hoPullback.path _ _ = hoPullback.path f₀ g₀ ≫
        (ihom Δ[1]).map ((endsBack (A.obj j)).app (op ⦋1⦌)) :=
    hoPullback.map_path _ _ _ (NatTrans.congr_app (ends_comp_endsBack _) _)
      (NatTrans.congr_app (objPoints_comp_endsBack _ _ _) _)
  have hl := ((lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality
        (squareTailHom n).op).symm
  have hr := ((lift ((A.obj j).objPoint (markedEnd g j (q 0)))
    ((A.obj j).objPoint (markedEnd g j (q 1)))).naturality (squareTailHom n).op).symm
  let f₁ := (lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (squareTail n))
  let g₁ := (lift ((A.obj j).objPoint (markedEnd g j (q 0)))
    ((A.obj j).objPoint (markedEnd g j (q 1)))).app (op (squareTail n))
  have u₁ : repointedArrow g j q (op (squareTail n)) ≫ hoPullback.fst _ _ =
      hoPullback.fst f₁ g₁ ≫ 𝟙 _ := hoPullback.map_fst _ _ _ _ _
  have v₁ : t ≫ hoPullback.fst f₁ g₁ = hoPullback.fst f₀ g₀ ≫
      ((A.obj j).curry _⦋1⦌).map (squareTailHom n).op := hoPullback.map_fst _ _ _ hl hr
  have u₃ : repointedArrow g j q (op (squareTail n)) ≫ hoPullback.path _ _ =
      hoPullback.path f₁ g₁ ≫ (ihom Δ[1]).map (pairFamily _) := hoPullback.map_path _ _ _ _ _
  have v₃ : t ≫ hoPullback.path f₁ g₁ = hoPullback.path f₀ g₀ ≫ (ihom Δ[1]).map
      (((A.obj j).curry _⦋0⦌ ⊗ (A.obj j).curry _⦋0⦌).map (squareTailHom n).op) :=
    hoPullback.map_path _ _ _ hl hr
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (hoPullback.mk_fst _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·) p₁)).symm
    refine Eq.trans ?_ (congrArg (fun u => SSet.const s ≫ hoPullback.fst _ _ ≫ u)
      (map_squareTailHom_comp_relabel (A := A) j))
    refine (congrArg SSet.const (repointedCell_eq _)).trans ?_
    refine ((SSet.const_comp _ _).symm.trans
      (congrArg (· ≫ _) (SSet.const_comp _ (hoPullback.fst _ _)).symm)).trans ?_
    refine (congrArg (fun u => (u ≫ _) ≫ _) hs).trans ?_
    refine (congrArg (fun u => u ≫ _) ((Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (u₁.trans (Category.comp_id _))).trans
        v₁))))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·) (Category.assoc _ _ _))
  · refine (hoPullback.mk_snd _ _ _ _ _).trans ?_
    refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    refine (vertexPower.lift_π (a := op ⦋1⦌) _ v).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ vertexPower.π (op ⦋1⦌) _ v)
      ((Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·) p₂))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ vertexPower.π (op ⦋1⦌) _ v) ((congrArg (SSet.const s ≫ ·)
      (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).trans (SSet.const_comp _ _)).symm
    refine congrArg SSet.const ?_
    refine (congrArg (objectMark g j) (repointedObject_repointedArrow g j q
      ((H.map (squareTailHom n).op).app (op ⦋0⦌) s) v)).trans ?_
    fin_cases v
    · exact (levelObject_markedEnd g j (q 0)).symm
    · exact (levelObject_markedEnd g j (q 1)).symm
  · refine (hoPullback.mk_path _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·) p₃)).symm
    refine (congrArg (fun u : Δ[0] ⟶ _ => u ≫ _) hs).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (SSet.const s ≫ ·) ?_)
    let c := ((A.obj j).curry _⦋0⦌ ⊗ (A.obj j).curry _⦋0⦌).map (squareTailHom n).op
    let p := pairFamily (((splitFirst (n + 1)).obj (A.obj j) _⦋0⦌).obj (op (squareTail n)))
    let z₀ := (vertexPower.obj (op ⦋1⦌)).map (zeroRowMap (A := A) j ⦋1⦌ ⦋1⦌)
    have e : c ≫ p ≫ z₀ = (endsBack (A.obj j)).app (op ⦋1⦌) := by
      refine vertexPower.hom_ext fun (v : Fin 2) => ?_
      refine Eq.trans ?_ (vertexPower.lift_π (a := op ⦋1⦌) _ v).symm
      refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·)
          (vertexPower.map_π (a := op ⦋1⦌) (zeroRowMap (A := A) j ⦋1⦌ ⦋1⦌) v)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋1⦌) _ v)))))).trans
              (Category.assoc _ _ _).symm) |>.trans ?_
      fin_cases v
      · exact (congrArg (· ≫ _) (tensorHom_fst _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) (map_squareTailHom_comp_zeroRowMap (A := A) j)))
      · exact (congrArg (· ≫ _) (tensorHom_snd _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (snd _ _ ≫ ·) (map_squareTailHom_comp_zeroRowMap (A := A) j)))
    refine Eq.trans ?_ (congrArg (fun u => hoPullback.path f₀ g₀ ≫ (ihom Δ[1]).map u) e)
    refine Eq.trans ?_ (congrArg (hoPullback.path f₀ g₀ ≫ ·)
      (((ihom Δ[1]).map_comp c (p ≫ z₀)).trans
        (congrArg ((ihom Δ[1]).map c ≫ ·) ((ihom Δ[1]).map_comp p z₀)))).symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (t ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) u₃).trans (Category.assoc _ _ _)))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) v₃)).trans (Category.assoc _ _ _)

end BraidedDualizability.FramedPart

end
