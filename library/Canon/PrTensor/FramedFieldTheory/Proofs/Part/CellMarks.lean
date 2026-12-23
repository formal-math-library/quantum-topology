/-
The markings of the faces of a point of a marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality

/-!
# The markings of the faces of a point of a marked part

A point of the marked part at an index `K` has, at each vertex of the second direction, a marked
simplex and a path to it from a face of the point below. When the marks form a covering the path
lifts, so every such face has a marking of its own.

## Main definitions and results

* `BraidedDualizability.FramedPart.markedFaceMap`, `markedVertexMap`, `markPathMap`: the faces,
  the marked simplices and the paths.
* `BraidedDualizability.FramedPart.cellMark`, `app_cellMark`: the marking of the face.
* `BraidedDualizability.FramedPart.exists_cellMark_edge`: along an edge.
* `BraidedDualizability.FramedPart.cellMark_map`: naturality in the diagram and in the index.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  {j : J} {K : Fin (n + 2) → SimplexCategory}

/-- A map to the later entries of an index from the zero index. -/
abbrev zeroVertex (K : Fin n → SimplexCategory) : zeroIndex n ⟶ K :=
  fun i => SimplexCategory.const ⦋0⦌ (K i) 0

/-- The face of an index at a vertex of the second direction. -/
def markFace (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    (consFunctor (n + 1)).obj (K 0, (consFunctor n).obj (⦋0⦌, zeroIndex n)) ⟶ K :=
  fun i => Fin.cases (𝟙 (K 0)) (fun i => Fin.cases (SimplexCategory.const ⦋0⦌ (K 1) v)
    (fun i => zeroVertex (fun l : Fin n => K l.succ.succ) i) i) i

/-- The faces at a vertex of the second direction. -/
def markedFaceMap (j : J) (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    ((markedPart B p).obj j).obj (op K) ⟶ (rowObjects B).obj (j, op (K 0)) :=
  ((markedPartι B p).app j).app (op K) ≫ (B.obj j).map (markFace K v).op

/-- The marked simplices at a vertex of the second direction. -/
def markedVertexMap (j : J) (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    ((markedPart B p).obj j).obj (op K) ⟶ M.obj (j, op (K 0)) :=
  hoPullback.snd (vertexLegAt (rows B) (j, op (K 0)) (op (K 1))
      (op fun l : Fin n => K l.succ.succ))
    ((vertexPower.obj (op (K 1))).map
      (markAt (rows B) p (j, op (K 0)) (op fun l : Fin n => K l.succ.succ))) ≫
    vertexPower.π (op (K 1)) (M.obj (j, op (K 0))) v

/-- The map forgetting markings at an index. -/
theorem markedPartι_app_app (j : J) (K : Fin (n + 2) → SimplexCategory) :
    ((markedPartι B p).app j).app (op K) =
      hoPullback.fst (vertexLegAt (rows B) (j, op (K 0)) (op (K 1))
        (op fun l : Fin n => K l.succ.succ))
        ((vertexPower.obj (op (K 1))).map
          (markAt (rows B) p (j, op (K 0)) (op fun l : Fin n => K l.succ.succ))) ≫
        ((rows B).obj (j, op (K 0))).map (relabelFirst n fun l => K l.succ).op ≫
          (B.obj j).map (relabelFirst (n + 1) K).op := by
  refine Eq.trans (b := (((repointedι (rows B) p).app (j, op (K 0))).app
    (op fun l => K l.succ) ≫ 𝟙 _) ≫ (B.obj j).map (relabelFirst (n + 1) K).op) rfl ?_
  rw [repointedι_app_app]
  rfl

/-- The paths from faces to their marked simplices. -/
def markPathMap (j : J) (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    ((markedPart B p).obj j).obj (op K) ⟶ pathSpace ((rowObjects B).obj (j, op (K 0))) :=
  hoPullback.path (vertexLegAt (rows B) (j, op (K 0)) (op (K 1))
      (op fun l : Fin n => K l.succ.succ))
    ((vertexPower.obj (op (K 1))).map
      (markAt (rows B) p (j, op (K 0)) (op fun l : Fin n => K l.succ.succ))) ≫
    (ihom Δ[1]).map (vertexPower.π (op (K 1)) _ v ≫
      ((((splitFirst n).obj ((rows B).obj (j, op (K 0)))).obj (op ⦋0⦌))).map
        (zeroVertex fun l : Fin n => K l.succ.succ).op)

/-- The paths start at the faces. -/
theorem markPathMap_zero (j : J) (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    markPathMap (p := p) j K v ≫ pathSpace.ev _ 0 = markedFaceMap (p := p) j K v := by
  let a : SimplexCategoryᵒᵖ := op (K 0)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun l : Fin n => K l.succ.succ
  have e₁ : vertexLegAt (rows B) (j, a) (op (K 1)) k ≫ vertexPower.π (op (K 1)) _ v =
      ((((splitFirst n).obj ((rows B).obj (j, a))).map
        (SimplexCategory.const ⦋0⦌ (K 1) v).op).app k) := rfl
  rw [markPathMap, markedFaceMap, markedPartι_app_app]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pathSpace.map_ev _ _))).trans ?_
  refine (hoPullback.condition₀_assoc _ _ _).symm.trans ?_
  refine (congrArg (hoPullback.fst _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
  let k' : Fin (n + 1) → SimplexCategory := fun l => K l.succ
  change (B.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 (K 0)) ((consFunctor n).map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ (K 1) v) (𝟙 k.unop))))).op ≫
    (B.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 (K 0)) ((consFunctor n).map
      (Prod.mkHom (𝟙 ⦋0⦌) (zeroVertex k.unop))))).op =
    ((B.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 (K 0)) (relabelFirst n k'))).op ≫
      (B.obj j).map (relabelFirst (n + 1) K).op) ≫ (B.obj j).map (markFace K v).op
  simp only [← Functor.map_comp, ← op_comp]
  refine congrArg (fun t => (B.obj j).map (Quiver.Hom.op t)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · show 𝟙 (K 0) ≫ 𝟙 (K 0) = 𝟙 (K 0) ≫ 𝟙 (K 0) ≫ 𝟙 (K 0)
    simp
  · show 𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ (K 1) v =
      SimplexCategory.const ⦋0⦌ (K 1) v ≫ 𝟙 (K 1) ≫ 𝟙 (K 1)
    simp
  · show zeroVertex k.unop i ≫ 𝟙 (k.unop i) = zeroVertex k.unop i ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- The paths end at the images of the marked simplices. -/
theorem markPathMap_one (j : J) (K : Fin (n + 2) → SimplexCategory) (v : Fin ((K 1).len + 1)) :
    markPathMap (p := p) j K v ≫ pathSpace.ev _ 1 =
      markedVertexMap (p := p) j K v ≫ p.app (j, op (K 0)) := by
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun l : Fin n => K l.succ.succ
  rw [markPathMap, markedVertexMap]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pathSpace.map_ev _ _))).trans ?_
  refine (hoPullback.condition₁_assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (vertexPower.map_π _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (vertexPower.π _ _ v ≫ ·) ?_)))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (p.app _ ≫ ·) ?_) (Category.comp_id _))
  refine ((((splitFirst n).obj ((rows B).obj (j, op (K 0)))).obj (op ⦋0⦌)).map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id _ _))
  exact Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)

variable (hp : ∀ x, IsCovering (p.app x))

/-- The marking of the face at a vertex of the second direction. -/
def cellMark (w : (((markedPart B p).obj j).obj (op K)) _⦋0⦌) (v : Fin ((K 1).len + 1)) :
    (M.obj (j, op (K 0))) _⦋0⦌ :=
  liftStart (hp (j, op (K 0))) (markPathMap_one (p := p) j K v) w

/-- The marking of a face lies over the face. -/
theorem app_cellMark (w : (((markedPart B p).obj j).obj (op K)) _⦋0⦌)
    (v : Fin ((K 1).len + 1)) :
    (p.app (j, op (K 0))).app (op ⦋0⦌) (cellMark hp w v) =
      (markedFaceMap (p := p) j K v).app (op ⦋0⦌) w :=
  (app_liftStart _ _ w).trans
    (congrArg (fun t => t.app (op ⦋0⦌) w) (markPathMap_zero (p := p) j K v))

/-- **Along an edge the markings of a face are the ends of a marked edge over the face's edge.** -/
theorem exists_cellMark_edge (E : (((markedPart B p).obj j).obj (op K)) _⦋1⦌)
    (v : Fin ((K 1).len + 1)) :
    ∃ s : (M.obj (j, op (K 0))) _⦋1⦌,
      (p.app (j, op (K 0))).app (op ⦋1⦌) s = (markedFaceMap (p := p) j K v).app (op ⦋1⦌) E ∧
      (M.obj (j, op (K 0))).δ 1 s =
        cellMark hp ((((markedPart B p).obj j).obj (op K)).δ 1 E) v ∧
      (M.obj (j, op (K 0))).δ 0 s =
        cellMark hp ((((markedPart B p).obj j).obj (op K)).δ 0 E) v := by
  obtain ⟨s, h, h₁, h₀⟩ :=
    exists_edge_liftStart (hp (j, op (K 0))) (markPathMap_one (p := p) j K v) E
  exact ⟨s, h.trans (congrArg (fun t => t.app (op ⦋1⦌) E) (markPathMap_zero (p := p) j K v)),
    h₁, h₀⟩

section Natural

variable {j' : J} (φ : j ⟶ j') {K' : Fin (n + 2) → SimplexCategory} (f : K' ⟶ K)

/-- The index of the levels of a map of the diagram and of indices. -/
abbrev levelIndexMap :
    ((((j, op (K 0)), op (K 1)), op fun l : Fin n => K l.succ.succ) :
      ((J × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ) ⟶
      (((j', op (K' 0)), op (K' 1)), op fun l : Fin n => K' l.succ.succ) :=
  Prod.mkHom (Prod.mkHom (Prod.mkHom φ (f 0).op) (f 1).op)
    (Quiver.Hom.op (X := fun l : Fin n => K' l.succ.succ) (Y := fun l : Fin n => K l.succ.succ)
      fun l => f l.succ.succ)

/-- The maps of the marked part are those of the homotopy fibre products. -/
theorem markedPart_map_eq :
    ((markedPart B p).obj j).map f.op ≫ ((markedPart B p).map φ).app (op K') =
      (hoPullbackFunctor (vertexLegs (rows B)) (markLegs (rows B) p)).map (levelIndexMap φ f) := by
  let H := hoPullbackFunctor (vertexLegs (rows B)) (markLegs (rows B) p)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun l : Fin n => K l.succ.succ
  let k' : (Fin n → SimplexCategory)ᵒᵖ := op fun l : Fin n => K' l.succ.succ
  let t : k ⟶ k' := (levelIndexMap φ f).2
  show (H.map (Prod.mkHom (Prod.mkHom (Prod.mkHom (𝟙 j) (f 0).op) (𝟙 (op (K 1)))) (𝟙 k)) ≫
      H.map (Prod.mkHom (Prod.mkHom (𝟙 (j, op (K' 0))) (f 1).op) (𝟙 k)) ≫
        H.map (Prod.mkHom (𝟙 ((j, op (K' 0)), op (K' 1))) t)) ≫
      H.map (Prod.mkHom (Prod.mkHom (Prod.mkHom φ (𝟙 (op (K' 0)))) (𝟙 (op (K' 1)))) (𝟙 k')) =
    H.map (levelIndexMap φ f)
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp]
  congr 1
  simp [levelIndexMap, t]

variable (v' : Fin ((K' 1).len + 1))
  (hf : ∀ l : Fin n, zeroVertex (fun l : Fin n => K' l.succ.succ) l ≫ f l.succ.succ =
    zeroVertex (fun l : Fin n => K l.succ.succ) l)

/-- The marked simplices are natural. -/
theorem markedPart_map_markedVertexMap :
    (((markedPart B p).obj j).map f.op ≫ ((markedPart B p).map φ).app (op K')) ≫
        markedVertexMap (p := p) j' K' v' =
      markedVertexMap (p := p) j K ((f 1).toOrderHom v') ≫ M.map (Prod.mkHom φ (f 0).op) := by
  rw [markedPart_map_eq]
  refine ((congrArg (· ≫ vertexPower.π (op (K' 1)) (M.obj (j', op (K' 0))) v')
    ((hoPullbackFunctor.snd (vertexLegs (rows B)) (markLegs (rows B) p)).naturality
      (levelIndexMap φ f))).trans (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
  exact (uncurry_vertexPowers_map_π (M ⋙ Functor.const _) (Prod.mkHom φ (f 0).op) (f 1).op
    (levelIndexMap φ f).2 v').trans (congrArg (_ ≫ ·) (Category.comp_id _))

include hf in
/-- The paths to the marked simplices are natural. -/
theorem markedPart_map_markPathMap :
    (((markedPart B p).obj j).map f.op ≫ ((markedPart B p).map φ).app (op K')) ≫
        markPathMap (p := p) j' K' v' =
      markPathMap (p := p) j K ((f 1).toOrderHom v') ≫
        (ihom Δ[1]).map ((rowObjects B).map (Prod.mkHom φ (f 0).op)) := by
  rw [markedPart_map_eq]
  let G := Functor.uncurry.obj (Functor.uncurry.obj (zeroRow (rows B) ⋙ vertexPowers n))
  let r := fun (j : J) (K : Fin (n + 2) → SimplexCategory) =>
    ((((splitFirst n).obj ((rows B).obj (j, op (K 0)))).obj (op ⦋0⦌))).map
      (zeroVertex fun l : Fin n => K l.succ.succ).op
  have e : G.map (levelIndexMap φ f) ≫ vertexPower.π (op (K' 1)) _ v' ≫ r j' K' =
      vertexPower.π (op (K 1)) _ ((f 1).toOrderHom v') ≫ r j K ≫
        (rowObjects B).map (Prod.mkHom φ (f 0).op) := by
    let e₀ : ((j, op (K 0)) : J × SimplexCategoryᵒᵖ) ⟶ (j', op (K' 0)) := Prod.mkHom φ (f 0).op
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r j' K')
      (uncurry_vertexPowers_map_π (zeroRow (rows B)) e₀ (f 1).op (levelIndexMap φ f).2 v')).trans
        ?_)
    refine (Category.assoc _ _ _).trans (congrArg (vertexPower.π (op (K 1)) _ _ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      (((zeroRow (rows B)).map e₀).naturality (zeroVertex fun l : Fin n => K l.succ.succ).op).symm)
    refine congrArg (((zeroRow (rows B)).map e₀).app _ ≫ ·) ?_
    refine (((zeroRow (rows B)).obj (j', op (K' 0))).map_comp _ _).symm.trans ?_
    exact congrArg (fun t => ((zeroRow (rows B)).obj (j', op (K' 0))).map (Quiver.Hom.op t))
      (funext hf)
  refine ((congrArg (· ≫ (ihom Δ[1]).map (vertexPower.π (op (K' 1)) _ v' ≫ r j' K'))
    (hoPullback.map_path _ _ (G.map (levelIndexMap φ f))
      ((vertexLegs (rows B)).naturality (levelIndexMap φ f)).symm
      ((markLegs (rows B) p).naturality (levelIndexMap φ f)).symm)).trans
      (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullback.path _ _ ≫ ·) ?_
  exact ((ihom Δ[1]).map_comp _ _).symm.trans
    ((congrArg (ihom Δ[1]).map (e.trans (Category.assoc _ _ _).symm)).trans
      ((ihom Δ[1]).map_comp _ _))

include hf in
/-- **The markings of the faces are natural.** -/
theorem cellMark_map (w : (((markedPart B p).obj j).obj (op K)) _⦋0⦌) :
    cellMark hp ((((markedPart B p).obj j).map f.op ≫
        ((markedPart B p).map φ).app (op K')).app (op ⦋0⦌) w) v' =
      (M.map (Prod.mkHom φ (f 0).op)).app (op ⦋0⦌) (cellMark hp w ((f 1).toOrderHom v')) :=
  liftStart_natural (hp (j, op (K 0))) (markPathMap_one (p := p) j K _) (hp (j', op (K' 0)))
    (markPathMap_one (p := p) j' K' v') _ _ _ (p.naturality (Prod.mkHom φ (f 0).op))
    (markedPart_map_markPathMap φ f v' hf) (markedPart_map_markedVertexMap φ f v') w

end Natural

end BraidedDualizability.FramedPart

end
