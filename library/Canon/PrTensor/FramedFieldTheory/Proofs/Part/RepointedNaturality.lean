/-
Pinned cells of a change of objects are natural.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedReading

/-!
# Naturality of pinned cells

A map of indices of cells reindexes the new objects of a vertex of a change of objects along its
first component and restricts its pinned cell. A map of the diagram maps both.

* `BraidedDualizability.FramedPart.repointedObject_restrictPoint`: the new objects.
* `BraidedDualizability.FramedPart.repointedPin_restrictPoint`: the pinned cell.
* `BraidedDualizability.FramedPart.repointedObject_imagePoint`, `repointedPin_imagePoint`: the
  same along a map of the diagram.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace BraidedDualizability.FramedPart

/-- The paths of a restricted point of a homotopy fibre product of diagrams. -/
theorem path_map_hoPullbackFunctor {I : Type*} [Category I] {F G H : I ⥤ SSet.{u}} (f : F ⟶ H)
    (g : G ⟶ H) {i i' : I} (φ : i ⟶ i') (x : (hoPullback (f.app i) (g.app i)) _⦋0⦌) :
    (hoPullback.path (f.app i') (g.app i')).app (op ⦋0⦌)
        (((hoPullbackFunctor f g).map φ).app (op ⦋0⦌) x) =
      ((ihom Δ[1]).map (H.map φ)).app (op ⦋0⦌)
        ((hoPullback.path (f.app i) (g.app i)).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (hoPullback.map_path (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm
      (g.naturality φ).symm)

section
variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace n) (j : J)

/-- The structure maps of a change of objects are those of the homotopy fibre products. -/
theorem repointed_map_eq {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K) :
    ((repointed A g).obj j).map f.op =
      (hoPullbackFunctor (vertexLegs A) (markLegs A g)).map
        (Prod.mkHom (Prod.mkHom (𝟙 j) (f 0).op)
          (Quiver.Hom.op (X := fun i : Fin n => K' i.succ) (Y := fun i : Fin n => K i.succ)
            fun i => f i.succ)) := by
  let H := hoPullbackFunctor (vertexLegs A) (markLegs A g)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun i : Fin n => K i.succ
  let k' : (Fin n → SimplexCategory)ᵒᵖ := op fun i : Fin n => K' i.succ
  let t : k ⟶ k' := (Quiver.Hom.op (X := fun i : Fin n => K' i.succ)
    (Y := fun i : Fin n => K i.succ) fun i => f i.succ)
  show H.map (Prod.mkHom (Prod.mkHom (𝟙 j) (f 0).op) (𝟙 k)) ≫
    H.map (Prod.mkHom (𝟙 (j, op (K' 0))) t) = H.map _
  rw [← H.map_comp]
  congr 1
  simp
  rfl

/-- A structure map of powers by vertices, at a vertex. -/
theorem uncurry_vertexPowers_map_π {m : ℕ} (Z : J ⥤ NUpleSimplicialSpace.{u} m) {j₁ j₂ : J}
    (e : j₁ ⟶ j₂) {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    {k k' : (Fin m → SimplexCategory)ᵒᵖ} (t : k ⟶ k') (v : Fin (a'.unop.len + 1)) :
    (Functor.uncurry.obj (Functor.uncurry.obj (Z ⋙ vertexPowers m))).map
        (Prod.mkHom (Prod.mkHom e θ) t) ≫ vertexPower.π a' ((Z.obj j₂).obj k') v =
      vertexPower.π a ((Z.obj j₁).obj k) (θ.unop.toOrderHom v) ≫ (Z.map e).app k ≫
        (Z.obj j₂).map t :=
  rfl

end

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)} {j : J} {a b a' b' : ℕ}
  (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)

/-- The map of indices of cells. -/
abbrev cellIndexMap (n : ℕ) {a b a' b' : SimplexCategory} (θ : a' ⟶ a) (χ : b' ⟶ b) :
    cellIndex n a' b' ⟶ cellIndex n a b :=
  (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ χ)

/-- The later entries of a map of indices of cells. -/
abbrev cellTailMap : (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ :
      (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶ op fun i : Fin (n + 1) => cellIndex n ⦋a'⦌ ⦋b'⦌ i.succ :=
  (Quiver.Hom.op (X := fun i : Fin (n + 1) => cellIndex n ⦋a'⦌ ⦋b'⦌ i.succ)
    (Y := fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)
    fun i => cellIndexMap n θ χ i.succ)

/-- The map of the levels of a change of objects along a map of indices of cells. -/
abbrev cellLevelMap :
    (((j, op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) :
      (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((j, op ⦋a'⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a'⦌ ⦋b'⦌ i.succ) :=
  Prod.mkHom (Prod.mkHom (𝟙 j) θ.op) (cellTailMap θ χ)

variable (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)

/-- The restricted vertex. -/
abbrev restrictPoint : (((repointed A g).obj j).obj (op (cellIndex n ⦋a'⦌ ⦋b'⦌))) _⦋0⦌ :=
  (((repointed A g).obj j).map (cellIndexMap n θ χ).op).app (op ⦋0⦌) z

/-- The components of a restricted vertex. -/
theorem repointedPoint_restrictPoint :
    repointedPoint (restrictPoint θ χ z) =
      ((hoPullbackFunctor (vertexLegs A) (markLegs A g)).map (cellLevelMap θ χ)).app (op ⦋0⦌)
        (repointedPoint z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) (repointed_map_eq g j (cellIndexMap n θ χ))

/-- **The new objects of a restricted vertex are those at the images of its vertices.** -/
theorem repointedObject_restrictPoint (v : Fin (a' + 1)) :
    repointedObject (restrictPoint θ χ z) v = repointedObject z (θ.toOrderHom v) := by
  let G : (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
    Functor.uncurry.obj (Functor.uncurry.obj ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)))
  have e : G.map (cellLevelMap (j := j) θ χ) ≫ vertexPower.π (op ⦋a'⦌) (Q.obj j) v =
      vertexPower.π (op ⦋a⦌) (Q.obj j) (θ.toOrderHom v) ≫ Q.map (𝟙 j) :=
    (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) (𝟙 j) θ.op (cellTailMap θ χ) v).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  let H := hoPullbackFunctor (vertexLegs A) (markLegs A g)
  let c := cellLevelMap (n := n) (j := j) θ χ
  let s' := (hoPullbackFunctor.snd (vertexLegs A) (markLegs A g))
  have h : H.map c ≫ s'.app _ ≫ vertexPower.π (op ⦋a'⦌) (Q.obj j) v =
      s'.app _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) (θ.toOrderHom v) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ vertexPower.π (op ⦋a'⦌) (Q.obj j) v) (s'.naturality c)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (s'.app _ ≫ ·) ?_)
    refine e.trans ?_
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [repointedObject, repointedPoint_restrictPoint]
  exact congrArg (fun t => t.app (op ⦋0⦌) (repointedPoint z)) h

/-- The cell under a restricted vertex is the restricted cell. -/
theorem repointedCell_restrictPoint :
    repointedCell (restrictPoint θ χ z) =
      ((A.obj j).map (cellIndexMap n θ χ).op).app (op ⦋0⦌) (repointedCell z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z)
    (((repointedι A g).app j).naturality (cellIndexMap n θ χ).op)

/-- The objects of the cells, restricted. -/
theorem zeroRowHom_comp_cellTailMap :
    zeroRowHom n ⦋a'⦌ ⦋b'⦌ ≫ (consFunctor (n + 1)).map
        (Prod.mkHom (𝟙 ⦋0⦌) (cellTailMap θ χ).unop) =
      cellIndexMap n (𝟙 ⦋0⦌) χ ≫ zeroRowHom n ⦋a⦌ ⦋b⦌ := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show 𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌ = 𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · show 𝟙 _ ≫ χ = χ ≫ 𝟙 _
      simp
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The pinned cell of a restricted vertex is the restricted pinned cell.** -/
theorem repointedPin_restrictPoint :
    repointedPin (restrictPoint θ χ z) =
      (((pinned ((A.obj j).cells 1)).map θ.op).app (op ⦋b'⦌)).app (op ⦋0⦌)
        ((((pinned ((A.obj j).cells 1)).obj (op ⦋a⦌)).map χ.op).app (op ⦋0⦌) (repointedPin z)) := by
  let M := (((pinned ((A.obj j).cells 1)).obj (op ⦋a⦌)).map χ.op) ≫
    (((pinned ((A.obj j).cells 1)).map θ.op).app (op ⦋b'⦌))
  change _ = M.app (op ⦋0⦌) (repointedPin z)
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ M)
  refine congrArg SSet.yonedaEquiv ?_
  let Y := (A.obj j).cells 1
  let V := vertexRows (discreteSpace (levelPoint Y 0))
  let W := vertexRows (Y _⦋0⦌)
  let fst' := pinnedι Y
  let snd' := marksLeg Y
  have hfst : M ≫ (fst'.app (op ⦋a'⦌)).app (op ⦋b'⦌) = (fst'.app (op ⦋a⦌)).app (op ⦋b⦌) ≫
      (Y.obj (op ⦋a⦌)).map χ.op ≫ (Y.map θ.op).app (op ⦋b'⦌) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((pinned Y).obj (op ⦋a⦌)).map χ.op ≫ ·)
      (congrArg (fun t => t.app (op ⦋b'⦌)) (fst'.naturality θ.op))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (Y.map θ.op).app (op ⦋b'⦌))
        ((fst'.app (op ⦋a⦌)).naturality χ.op)).trans ?_
    exact Category.assoc _ _ _
  have hsnd : M ≫ (snd'.app (op ⦋a'⦌)).app (op ⦋b'⦌) = (snd'.app (op ⦋a⦌)).app (op ⦋b⦌) ≫
      (V.obj (op ⦋a⦌)).map χ.op ≫ (V.map θ.op).app (op ⦋b'⦌) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((pinned Y).obj (op ⦋a⦌)).map χ.op ≫ ·)
      (congrArg (fun t => t.app (op ⦋b'⦌)) (snd'.naturality θ.op))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (V.map θ.op).app (op ⦋b'⦌))
        ((snd'.app (op ⦋a⦌)).naturality χ.op)).trans ?_
    exact Category.assoc _ _ _
  have hpath : M ≫ hoPullback.path (((vertexLeg Y).app (op ⦋a'⦌)).app (op ⦋b'⦌))
        (((markLeg Y).app (op ⦋a'⦌)).app (op ⦋b'⦌)) =
      hoPullback.path (((vertexLeg Y).app (op ⦋a⦌)).app (op ⦋b⦌))
          (((markLeg Y).app (op ⦋a⦌)).app (op ⦋b⦌)) ≫
        (ihom Δ[1]).map ((W.obj (op ⦋a⦌)).map χ.op ≫ (W.map θ.op).app (op ⦋b'⦌)) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((pinned Y).obj (op ⦋a⦌)).map χ.op ≫ ·)
      (hoPullback.map_path _ _ _
        (congrArg (fun t => t.app (op ⦋b'⦌)) ((vertexLeg Y).naturality θ.op)).symm
        (congrArg (fun t => t.app (op ⦋b'⦌)) ((markLeg Y).naturality θ.op)).symm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (ihom Δ[1]).map ((W.map θ.op).app (op ⦋b'⦌)))
      (hoPullback.map_path _ _ _ (((vertexLeg Y).app (op ⦋a⦌)).naturality χ.op).symm
        (((markLeg Y).app (op ⦋a⦌)).naturality χ.op).symm)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← CategoryTheory.Functor.map_comp]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.mk_fst]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·) hfst).symm
    refine Eq.trans ?_ (hoPullback.mk_fst_assoc _ _ _ _ _ _).symm
    rw [repointedCell_restrictPoint]
    refine eq_of_comp_yonedaEquiv ?_
    refine (SSet.yonedaEquiv_const _).trans ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app_apply]
    refine Eq.trans ?_ (map_app_map_app (A.obj j) (cellIndexMap n (𝟙 ⦋a⦌) χ)
      (cellIndexMap n θ (𝟙 ⦋b'⦌)) (repointedCell z)).symm
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  · rw [hoPullback.mk_snd]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·) hsnd).symm
    refine Eq.trans ?_ (hoPullback.mk_snd_assoc _ _ _ _ _ _).symm
    refine vertexPower.hom_ext fun v => ?_
    refine Eq.trans (vertexPower.lift_π _ _) ?_
    rw [repointedObject_restrictPoint]
    rfl
  · rw [hoPullback.mk_path]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·) hpath).symm
    refine Eq.trans ?_ (hoPullback.mk_path_assoc _ _ _ _ _ _).symm
    let C : (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
      Functor.uncurry.obj (Functor.uncurry.obj (zeroRow A ⋙ vertexPowers (n + 1)))
    have hC : C.map (cellLevelMap (n := n) (j := j) θ χ) ≫
        (vertexPower.obj (op ⦋a'⦌)).map (zeroRowMap j ⦋a'⦌ ⦋b'⦌) =
          (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j ⦋a⦌ ⦋b⦌) ≫
            (W.obj (op ⦋a⦌)).map χ.op ≫ (W.map θ.op).app (op ⦋b'⦌) := by
      refine vertexPower.hom_ext fun v => ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (C.map (cellLevelMap (n := n) (j := j) θ χ) ≫ ·)
        (vertexPower.map_π _ v)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ zeroRowMap j ⦋a'⦌ ⦋b'⦌)
        (uncurry_vertexPowers_map_π (zeroRow A) (𝟙 j) θ.op (cellTailMap θ χ) v)).trans ?_
      refine Eq.trans ?_ (b := vertexPower.π (op ⦋a⦌) _ (θ.toOrderHom v) ≫
        zeroRowMap j ⦋a⦌ ⦋b⦌ ≫ (Y _⦋0⦌).map χ.op) rfl
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (vertexPower.π (op ⦋a⦌) _ (θ.toOrderHom v) ≫ ·) ?_
      rw [show (zeroRow A).map (𝟙 j) = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
        NatTrans.id_app]
      refine (congrArg (· ≫ zeroRowMap j ⦋a'⦌ ⦋b'⦌) (Category.id_comp _)).trans ?_
      refine Eq.trans (b := (A.obj j).map ((zeroRowHom n ⦋a'⦌ ⦋b'⦌ ≫ (consFunctor (n + 1)).map
        (Prod.mkHom (𝟙 ⦋0⦌) (cellTailMap θ χ).unop)).op)) ?_ ?_
      · rw [op_comp, CategoryTheory.Functor.map_comp]
        rfl
      · rw [zeroRowHom_comp_cellTailMap, op_comp, CategoryTheory.Functor.map_comp]
        rfl
    refine eq_of_comp_yonedaEquiv ?_
    rw [repointedPathMap, repointedPathMap]
    simp only [Category.assoc, SSet.yonedaEquiv_comp]
    refine ((congrArg _ (SSet.yonedaEquiv_const _))).trans ?_
    refine Eq.trans ?_ (congrArg _ (SSet.yonedaEquiv_const _)).symm
    have hp : (hoPullback.path
          (vertexLegAt A j (op ⦋a'⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a'⦌ ⦋b'⦌ i.succ))
          ((vertexPower.obj (op ⦋a'⦌)).map
            (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a'⦌ ⦋b'⦌ i.succ)))).app (op ⦋0⦌)
          (repointedPoint (restrictPoint θ χ z)) =
        ((ihom Δ[1]).map (C.map (cellLevelMap (n := n) (j := j) θ χ))).app (op ⦋0⦌)
          ((hoPullback.path
            (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
            ((vertexPower.obj (op ⦋a⦌)).map
              (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))).app (op ⦋0⦌)
            (repointedPoint z)) := by
      rw [repointedPoint_restrictPoint]
      exact path_map_hoPullbackFunctor (vertexLegs A) (markLegs A g)
        (cellLevelMap (n := n) (j := j) θ χ) (repointedPoint z)
    refine (congrArg (((ihom Δ[1]).map
      ((vertexPower.obj (op ⦋a'⦌)).map (zeroRowMap j ⦋a'⦌ ⦋b'⦌))).app (op ⦋0⦌)) hp).trans ?_
    exact congrArg (fun t => ((ihom Δ[1]).map t).app (op ⦋0⦌)
      ((hoPullback.path
            (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
            ((vertexPower.obj (op ⦋a⦌)).map
              (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))).app (op ⦋0⦌)
            (repointedPoint z))) hC

section Diagram

variable {j' : J} (e : j ⟶ j') (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)

/-- The map of the levels of a change of objects along a map of the diagram. -/
abbrev diagramLevelMap :
    (((j, op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) :
      (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((j', op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) :=
  Prod.mkHom (Prod.mkHom e (𝟙 _)) (𝟙 _)

/-- The image of a vertex along a map of the diagram. -/
abbrev imagePoint : (((repointed A g).obj j').obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  (((repointed A g).map e).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z

/-- The components of an image vertex. -/
theorem repointedPoint_imagePoint :
    repointedPoint (imagePoint e z) =
      ((hoPullbackFunctor (vertexLegs A) (markLegs A g)).map (diagramLevelMap e)).app (op ⦋0⦌)
        (repointedPoint z) :=
  rfl

/-- **The new objects of an image vertex are the images of its new objects.** -/
theorem repointedObject_imagePoint (v : Fin (a + 1)) :
    repointedObject (imagePoint e z) v = (Q.map e).app (op ⦋0⦌) (repointedObject z v) := by
  let G : (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
    Functor.uncurry.obj (Functor.uncurry.obj ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)))
  let c := diagramLevelMap (n := n) (a := a) (b := b) e
  let s' := (hoPullbackFunctor.snd (vertexLegs A) (markLegs A g))
  have h : (hoPullbackFunctor (vertexLegs A) (markLegs A g)).map c ≫
        s'.app _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j') v =
      s'.app _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) v ≫ Q.map e := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ vertexPower.π (op ⦋a⦌) (Q.obj j') v) (s'.naturality c)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (s'.app _ ≫ ·) ?_)
    exact (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) e (𝟙 (op ⦋a⦌))
      (𝟙 (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) v).trans
        (congrArg (vertexPower.π (op ⦋a⦌) (Q.obj j) v ≫ ·) (Category.comp_id _))
  rw [repointedObject, repointedPoint_imagePoint]
  exact congrArg (fun t => t.app (op ⦋0⦌) (repointedPoint z)) h

/-- The mark of an image of a new object is the image of its mark. -/
theorem objectMark_map (q : (Q.obj j) _⦋0⦌) :
    objectMark g j' ((Q.map e).app (op ⦋0⦌) q) =
      mapPoint (cellsMap 1 (A.map e)) (objectMark g j q) := by
  unfold objectMark
  refine (congrArg (((A.obj j').map (simplexIndexIso n ⦋0⦌).hom.op).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) q) (g.naturality e))).trans ?_
  exact (congrArg (fun t => t.app (op ⦋0⦌) ((g.app j).app (op ⦋0⦌) q))
    ((A.map e).naturality (simplexIndexIso n ⦋0⦌).hom.op)).symm

/-- **The pinned cell of an image vertex is the image of the pinned cell.** -/
theorem repointedPin_imagePoint :
    repointedPin (imagePoint e z) =
      (((pinnedMap (cellsMap 1 (A.map e))).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
        (repointedPin z) := by
  let φ := cellsMap 1 (A.map e)
  let M := ((pinnedMap φ).app (op ⦋a⦌)).app (op ⦋b⦌)
  change _ = M.app (op ⦋0⦌) (repointedPin z)
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ M)
  refine congrArg SSet.yonedaEquiv ?_
  have hf := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌)) (vertexLeg_naturality φ)
  have hg := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌)) (markLeg_naturality φ)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.mk_fst]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·)
      (hoPullback.map_fst _ _ _ hf hg)).symm
    refine Eq.trans ?_ (hoPullback.mk_fst_assoc _ _ _ _ _ _).symm
    refine eq_of_comp_yonedaEquiv ?_
    refine (SSet.yonedaEquiv_const _).trans ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact congrArg (fun t => (t.app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z)
      ((repointedι A g).naturality e)
  · rw [hoPullback.mk_snd]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·)
      (hoPullback.map_snd _ _ _ hf hg)).symm
    refine Eq.trans ?_ (hoPullback.mk_snd_assoc _ _ _ _ _ _).symm
    refine vertexPower.hom_ext fun v => ?_
    refine Eq.trans (vertexPower.lift_π _ _) ?_
    rw [repointedObject_imagePoint, objectMark_map]
    refine eq_of_comp_yonedaEquiv ?_
    refine (SSet.yonedaEquiv_const _).trans ?_
    rfl
  · rw [hoPullback.mk_path]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (hoPullback.mk _ _ _ _ _ ≫ ·)
      (hoPullback.map_path _ _ _ hf hg)).symm
    refine Eq.trans ?_ (hoPullback.mk_path_assoc _ _ _ _ _ _).symm
    let C : (J × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
      Functor.uncurry.obj (Functor.uncurry.obj (zeroRow A ⋙ vertexPowers (n + 1)))
    have hC : C.map (diagramLevelMap (n := n) (a := a) (b := b) e) ≫
        (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j' ⦋a⦌ ⦋b⦌) =
          (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j ⦋a⦌ ⦋b⦌) ≫
            ((vertexRowsMap (φ.app (op ⦋0⦌))).app (op ⦋a⦌)).app (op ⦋b⦌) := by
      refine vertexPower.hom_ext fun v => ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (C.map (diagramLevelMap (n := n) (a := a) (b := b) e) ≫ ·)
        (vertexPower.map_π _ v)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ zeroRowMap j' ⦋a⦌ ⦋b⦌)
        (uncurry_vertexPowers_map_π (zeroRow A) e (𝟙 (op ⦋a⦌))
          (𝟙 (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) v)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (b := vertexPower.π (op ⦋a⦌) _ v ≫
        zeroRowMap j ⦋a⦌ ⦋b⦌ ≫ (φ.app (op ⦋0⦌)).app (op ⦋b⦌)) rfl
      refine congrArg (vertexPower.π (op ⦋a⦌) _ v ≫ ·) ?_
      rw [show ((zeroRow A).obj j').map (𝟙 (op fun i : Fin (n + 1) =>
        cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
      refine (congrArg (· ≫ zeroRowMap j' ⦋a⦌ ⦋b⦌) (Category.comp_id _)).trans ?_
      exact ((A.map e).naturality (zeroRowHom n ⦋a⦌ ⦋b⦌).op).symm
    refine eq_of_comp_yonedaEquiv ?_
    rw [repointedPathMap, repointedPathMap]
    simp only [Category.assoc, SSet.yonedaEquiv_comp]
    refine ((congrArg _ (SSet.yonedaEquiv_const _))).trans ?_
    refine Eq.trans ?_ (congrArg _ (SSet.yonedaEquiv_const _)).symm
    have hp : (hoPullback.path
          (vertexLegAt A j' (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
          ((vertexPower.obj (op ⦋a⦌)).map
            (markAt A g j' (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))).app (op ⦋0⦌)
          (repointedPoint (imagePoint e z)) =
        ((ihom Δ[1]).map (C.map (diagramLevelMap (n := n) (a := a) (b := b) e))).app (op ⦋0⦌)
          ((hoPullback.path
            (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
            ((vertexPower.obj (op ⦋a⦌)).map
              (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))).app (op ⦋0⦌)
            (repointedPoint z)) := by
      rw [repointedPoint_imagePoint]
      exact path_map_hoPullbackFunctor (vertexLegs A) (markLegs A g)
        (diagramLevelMap (n := n) (a := a) (b := b) e) (repointedPoint z)
    refine (congrArg (((ihom Δ[1]).map
      ((vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j' ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌)) hp).trans ?_
    exact congrArg (fun t => ((ihom Δ[1]).map t).app (op ⦋0⦌)
      ((hoPullback.path
            (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
            ((vertexPower.obj (op ⦋a⦌)).map
              (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))).app (op ⦋0⦌)
            (repointedPoint z))) hC

end Diagram

end BraidedDualizability.FramedPart
