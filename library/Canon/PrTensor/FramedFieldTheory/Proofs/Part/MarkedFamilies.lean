/-
Spaces of marked families of pointed simplices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ChainArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ConstantFamilies
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFunctors
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingMarks

/-!
# Marked families and pointed objects

A simplicial space whose simplices carry marked families of pointed simplices in a bisimplicial
space, functorially, with constant edges out of the base object in the simplices of each level,
has a functor on its homotopy category to the pointed objects: an edge gives its 1-morphism with
its pointing. The two ends of a path of edges give one morphism, as the evaluations of the pinned
power by the interval are faithful left inverses of the constant families.

## Main definitions and results

* `BraidedDualizability.FFT.MarkedFamilies`, `MarkedFamilies.IsConstant`
* `MarkedFamilies.edgeFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A family over a simplex as an object of the category of families. -/
abbrev familyObj (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {e : levelPoint Y 0} {a d : ℕ}
    (A : SimplexFamily Y e Δ[d] a) : FamilyObj.{u} :=
  { space := Y
    base := e
    param := Δ[d]
    row := isSegalSpace_powerSpace_row hY d
    column := isSegalSpace_powerSpace_column hY hc d
    length := a
    family := A }

variable (hY : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (e : levelPoint Y 0)

/-- Marked families at all simplices of a simplicial space, functorially. -/
structure MarkedFamilies (Z : SimplicialObject SSet.{u}) where
  /-- The family of a simplex. -/
  family {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) : SimplexFamily Y e Δ[d] a
  isImage {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌) (z : (Z _⦋a⦌) _⦋d⦌) :
    (family z).IsImage (family ((Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op z))) (𝟙 Y)
      (SSet.stdSimplex.map κ) θ
  /-- Its marking. -/
  marking {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) :
    (FamilyObj.toChainObj (familyObj hY hc (family z))).data.Marking
  marking_map {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌) (z : (Z _⦋a⦌) _⦋d⦌) :
    PointedChain.Hom.mapMarking
        (FamilyObj.toChain.map (X := familyObj hY hc (family z))
          (Y := familyObj hY hc (family ((Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op z))))
          ⟨𝟙 Y, SSet.stdSimplex.map κ, θ, isImage θ κ z⟩) (marking z) =
      marking ((Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op z))

/-- The pinned power by a simplex is marked. -/
abbrev powerMarked (d : ℕ) :
    IsMarked (pinnedMark (powerSpace (Δ[d] : SSet.{u}) Y)) :=
  isMarked_pinned (isSegalSpace_powerSpace_row hY d) (isSegalSpace_powerSpace_column hY hc d)

/-- The base object of the pinned power by a simplex. -/
abbrev baseObj (d : ℕ) : MarkedBicat (powerMarked hY hc d) :=
  ⟨familyPoint (SSet.const e : (Δ[d] : SSet.{u}) ⟶ _)⟩

/-- The map of pinned powers along a map of simplices. -/
abbrev operatorMarkMap {d d' : ℕ} (κ : ⦋d'⦌ ⟶ ⦋d⦌) :
    MarkMap (powerMarked hY hc d) (powerMarked hY hc d') :=
  pinnedMarkMap (SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map κ))
    (isSegalSpace_powerSpace_row hY d) (isSegalSpace_powerSpace_column hY hc d)
    (isSegalSpace_powerSpace_row hY d') (isSegalSpace_powerSpace_column hY hc d')

variable {hY hc e}

/-- The base objects correspond. -/
theorem operatorMarkMap_obj_baseObj {d d' : ℕ} (κ : ⦋d'⦌ ⟶ ⦋d⦌) :
    (operatorMarkMap hY hc κ).obj (baseObj hY hc e d) = baseObj hY hc e d' :=
  congrArg MarkedBicat.mk (SimplexFamily.mapPoint_spaceMap_base _)

/-- The maps of pinned powers compose. -/
theorem markMapComp_operatorMarkMap {d d' d'' : ℕ} (κ : ⦋d'⦌ ⟶ ⦋d⦌) (κ' : ⦋d''⦌ ⟶ ⦋d'⦌) :
    markMapComp (operatorMarkMap hY hc κ) (operatorMarkMap hY hc κ') =
      operatorMarkMap hY hc (κ' ≫ κ) := by
  have h : SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map κ) ≫
      SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map κ') =
        SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map (κ' ≫ κ)) :=
    (FamilyObj.spaceMap_comp (𝟙 Y) (𝟙 Y) (SSet.stdSimplex.map κ)
        (SSet.stdSimplex.map κ')).symm.trans
      (congrArg₂ SimplexFamily.spaceMap (Category.comp_id _) (SSet.stdSimplex.map_comp κ' κ).symm)
  refine FamilyObj.markMap_ext ((Bridge.pinnedMap_comp _ _).trans (congrArg pinnedMap h))
    (funext fun x => ?_)
  exact congrArg (fun t => mapPoint t x) h

/-- The map of pinned powers along an identity is the identity. -/
theorem operatorMarkMap_id (d : ℕ) :
    operatorMarkMap hY hc (𝟙 ⦋d⦌) = markMapId (powerMarked hY hc d) := by
  have h : SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map (𝟙 ⦋d⦌)) = 𝟙 _ :=
    (congrArg (SimplexFamily.spaceMap (𝟙 Y)) (SSet.stdSimplex.map_id _)).trans
      (FamilyObj.spaceMap_id _ _)
  refine FamilyObj.markMap_ext ((congrArg pinnedMap h).trans (Bridge.pinnedMap_id _))
    (funext fun x => ?_)
  exact congrArg (fun t => mapPoint t x) h

/-- Restrictions of pinned powers are bijective on cells. -/
theorem bijective_cell_operatorMarkMap {d d' : ℕ} (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    {b c : MarkedBicat (powerMarked hY hc d)} (f g : MarkedArr (powerMarked hY hc d) b c) :
    Function.Bijective fun α : f.point ⟶ g.point => (operatorMarkMap hY hc κ).cell α := by
  have h : ∀ a b, IsWeakEquivalence
      (((SimplexFamily.spaceMap (𝟙 Y) (SSet.stdSimplex.map κ)).app a).app b) := fun a b => by
    refine (isWeakEquivalence_powerRestrict_app (isWeakEquivalence_stdSimplex_map _) hY a b).comp ?_
    exact @isWeakEquivalence_of_isIso _ _ _
      (inferInstanceAs (IsIso ((ihom (Δ[d'] : SSet.{u})).map (((𝟙 Y : Y ⟶ Y).app a).app b))))
  exact FramedPart.bijective_cell_pinnedMarkMap
    (hY := isSegalSpace_powerSpace_row hY d) (hc := isSegalSpace_powerSpace_column hY hc d) _
    (isSegalSpace_powerSpace_row hY d') (isSegalSpace_powerSpace_column hY hc d') (h _) (h _) f g

namespace MarkedFamilies

variable {Z : SimplicialObject SSet.{u}} (M : MarkedFamilies hY hc e Z)

/-- The pointed object of a vertex of a simplex. -/
def vertexObj {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) (v : Fin (a + 1)) : PointedObj (baseObj hY hc e d) :=
  (FamilyObj.toChainObj (familyObj hY hc (M.family z))).data.pointedObj v

/-- The morphism of pointed objects between two vertices of a simplex. -/
def simplexArrow {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) {i j : Fin (a + 1)} (hij : i ≤ j) :
    Arrow (PointedObj (baseObj hY hc e d)) :=
  Arrow.mk ((M.marking z).functor.map (homOfLE hij))

/-- The source of the morphism between two vertices. -/
theorem left_simplexArrow {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) {i j : Fin (a + 1)} (hij : i ≤ j) :
    (M.simplexArrow z hij).left = M.vertexObj z i :=
  rfl

/-- The target of the morphism between two vertices. -/
theorem right_simplexArrow {a d : ℕ} (z : (Z _⦋a⦌) _⦋d⦌) {i j : Fin (a + 1)} (hij : i ≤ j) :
    (M.simplexArrow z hij).right = M.vertexObj z j :=
  rfl

/-- The morphisms of an image are the images of the morphisms. -/
theorem simplexArrow_map {a a' d d' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋d'⦌ ⟶ ⦋d⦌) (z : (Z _⦋a⦌) _⦋d⦌)
    {i j : Fin (a' + 1)} (hij : i ≤ j) :
    M.simplexArrow ((Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op z)) hij =
      (mapPointed (operatorMarkMap hY hc κ) (operatorMarkMap_obj_baseObj (e := e) κ)).mapArrow.obj
        (M.simplexArrow z (θ.toOrderHom.monotone hij)) := by
  rw [simplexArrow, ← M.marking_map θ κ z]
  refine Eq.trans ?_ (PointedChain.valueArrow_mapMarking
    (FamilyObj.toChain.map (X := familyObj hY hc (M.family z))
      (Y := familyObj hY hc (M.family ((Z.map θ.op).app _ ((Z _⦋a⦌).map κ.op z))))
      ⟨𝟙 Y, SSet.stdSimplex.map κ, θ, M.isImage θ κ z⟩)
    (markMapId (powerMarked hY hc d')) rfl (operatorMarkMap hY hc κ)
    (FamilyObj.markMap_ext (Category.comp_id _) rfl) (operatorMarkMap_obj_baseObj (e := e) κ)
    (M.marking z) hij)
  have key : ∀ (φ : Arrow (PointedObj (baseObj hY hc e d'))),
      φ = (mapPointed (markMapId (powerMarked hY hc d'))
        (rfl : _ = baseObj hY hc e d')).mapArrow.obj φ := fun φ =>
    (congrArg (fun T : PointedObj (baseObj hY hc e d') ⥤ PointedObj (baseObj hY hc e d') =>
      T.mapArrow.obj φ) (mapPointed_id (h := powerMarked hY hc d') rfl)).symm
  exact key _

/-- The morphisms of a face. -/
theorem simplexArrow_face {a a' d : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (z : (Z _⦋a⦌) _⦋d⦌)
    {i j : Fin (a' + 1)} (hij : i ≤ j) :
    M.simplexArrow ((Z.map θ.op).app _ z) hij =
      M.simplexArrow z (θ.toOrderHom.monotone hij) := by
  have h := M.simplexArrow_map θ (𝟙 ⦋d⦌) z hij
  have e₁ : (Z _⦋a⦌).map (𝟙 ⦋d⦌ : ⦋d⦌ ⟶ ⦋d⦌).op z = z := by simp
  rw [e₁] at h
  refine h.trans ?_
  have key : ∀ (F : MarkMap (powerMarked hY hc d) (powerMarked hY hc d))
      (hF : F = markMapId (powerMarked hY hc d))
      (ha : F.obj (baseObj hY hc e d) = baseObj hY hc e d)
      (φ : Arrow (PointedObj (baseObj hY hc e d))), (mapPointed F ha).mapArrow.obj φ = φ := by
    rintro _ rfl ha φ
    exact congrArg (fun T : PointedObj (baseObj hY hc e d) ⥤ PointedObj (baseObj hY hc e d) =>
      T.mapArrow.obj φ) (mapPointed_id ha)
  exact key _ (operatorMarkMap_id d) _ _

/-- The edges out of the base object are constant in the simplices of each level. -/
def IsConstant : Prop :=
  ∀ {a : ℕ} (w : (Z _⦋a⦌) _⦋1⦌) (v : Fin (a + 1)),
    (M.family w).edge v =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ (M.family w).edge v ∧
      (M.family w).start v =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ (M.family w).start v

variable {M}

/-- The vertices of a path are the images of the pointed object at its start. -/
theorem IsConstant.obj_vertexObj_eq (hM : M.IsConstant) {a : ℕ} (w : (Z _⦋a⦌) _⦋1⦌)
    (v : Fin (a + 1)) :
    (mapPointed (operatorMarkMap hY hc (SimplexCategory.σ 0))
        (operatorMarkMap_obj_baseObj (e := e) _)).obj (M.vertexObj ((Z _⦋a⦌).δ 1 w) v) =
      M.vertexObj w v := by
  have hd : (Z.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op).app _ ((Z _⦋a⦌).δ 1 w) = (Z _⦋a⦌).δ 1 w := by simp
  have hI := M.isImage (𝟙 ⦋a⦌) (SimplexCategory.δ 1) w
  change (M.family w).IsImage (M.family ((Z.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op).app _
    ((Z _⦋a⦌).δ 1 w))) _ _ _ at hI
  rw [hd] at hI
  refine SimplexFamily.pointedObj_chain_comap (M.family ((Z _⦋a⦌).δ 1 w)) (M.family w)
    (SSet.stdSimplex.map (SimplexCategory.σ 0)) v v ?_ ?_
  · exact (hM w v).1.trans (congrArg (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ ·)
      (((congrArg (_ ≫ ·) (Category.comp_id _)).symm).trans (hI.edge v)))
  · exact (hM w v).2.trans (congrArg (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ ·)
      (((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _))).symm).trans (hI.start v)))

/-- **The two ends of a path of simplices have the same morphisms.** -/
theorem IsConstant.simplexArrow_δ_eq (hM : M.IsConstant) {a : ℕ} (w : (Z _⦋a⦌) _⦋1⦌)
    {i j : Fin (a + 1)} (hij : i ≤ j) :
    M.simplexArrow ((Z _⦋a⦌).δ 0 w) hij = M.simplexArrow ((Z _⦋a⦌).δ 1 w) hij := by
  let T := mapPointed (operatorMarkMap hY hc (SimplexCategory.σ (0 : Fin 1)))
    (operatorMarkMap_obj_baseObj (e := e) _)
  let S := fun t : Fin 2 => mapPointed (operatorMarkMap hY hc (SimplexCategory.δ t))
    (operatorMarkMap_obj_baseObj (e := e) _)
  have hT : ∀ t, T ⋙ S t = 𝟭 _ := fun t => by
    have hid : SimplexCategory.δ t ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    have e₁ := (markMapComp_operatorMarkMap (hY := hY) (hc := hc) (SimplexCategory.σ (0 : Fin 1))
      (SimplexCategory.δ t)).trans ((congrArg (operatorMarkMap hY hc) hid).trans
        (operatorMarkMap_id 0))
    have key : ∀ (F : MarkMap (powerMarked hY hc 0) (powerMarked hY hc 0))
        (_ : F = markMapId (powerMarked hY hc 0))
        (ha : F.obj (baseObj hY hc e 0) = baseObj hY hc e 0), mapPointed F ha = 𝟭 _ := by
      rintro _ rfl ha
      exact mapPointed_id ha
    exact (mapPointed_comp _ _ (operatorMarkMap_obj_baseObj (e := e) _)
      (operatorMarkMap_obj_baseObj (e := e) _) ((congrArg
        (fun F : MarkMap (powerMarked hY hc 0) (powerMarked hY hc 0) =>
          F.obj (baseObj hY hc e 0)) e₁).trans rfl)).symm.trans (key _ e₁ _)
  have hS : ∀ t, M.simplexArrow ((Z _⦋a⦌).δ t w) hij =
      (S t).mapArrow.obj (M.simplexArrow w hij) := fun t => by
    have h := M.simplexArrow_map (𝟙 ⦋a⦌) (SimplexCategory.δ t) w hij
    rw [show (Z.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op).app _ ((Z _⦋a⦌).map (SimplexCategory.δ t).op w) =
      (Z _⦋a⦌).δ t w by simp; rfl] at h
    exact h
  have : (S 0).Faithful :=
    faithful_mapPointed _ _ fun f g => bijective_cell_operatorMarkMap _ f g
  rw [hS, hS]
  have key : ∀ (P Q : PointedObj (baseObj hY hc e 1)) (φ : P ⟶ Q)
      (x y : PointedObj (baseObj hY hc e 0)), T.obj x = P → T.obj y = Q →
      (S 0).mapArrow.obj (Arrow.mk φ) = (S 1).mapArrow.obj (Arrow.mk φ) := by
    intro P Q φ x y ex ey
    subst ex ey
    exact mapArrow_eq_of_rightInverse T (hT 0) (hT 1) φ
  exact key _ _ _ _ _ (hM.obj_vertexObj_eq w i) (hM.obj_vertexObj_eq w j)

variable (hM : M.IsConstant)
include hM

/-- The two ends of a path of vertices have the same pointed object. -/
theorem IsConstant.vertexObj_δ_eq {a : ℕ} (w : (Z _⦋a⦌) _⦋1⦌) (v : Fin (a + 1)) :
    M.vertexObj ((Z _⦋a⦌).δ 0 w) v = M.vertexObj ((Z _⦋a⦌).δ 1 w) v := by
  have h := congrArg Comma.left (hM.simplexArrow_δ_eq w (le_refl v))
  exact (M.left_simplexArrow _ _).symm.trans (h.trans (M.left_simplexArrow _ _))

/-- **The functor on edges of marked families with constant edges.** -/
def edgeFunctor : EdgeFunctor Z (PointedObj (baseObj hY hc e 0)) where
  obj := SSet.π₀.lift (fun z => M.vertexObj z 0) fun x y w => by
    have h := hM.vertexObj_δ_eq w.edge 0
    rw [w.src_eq, w.tgt_eq] at h
    exact h.symm
  arrow := SSet.π₀.lift (fun z => M.simplexArrow z (Fin.zero_le 1)) fun x y w => by
    have h := hM.simplexArrow_δ_eq w.edge (Fin.zero_le 1)
    rw [w.src_eq, w.tgt_eq] at h
    exact h.symm
  left_arrow z := by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk]
    exact ((M.left_simplexArrow z (Fin.zero_le 1)).trans
      (M.left_simplexArrow z (le_refl (0 : Fin 2))).symm).trans
      ((congrArg Comma.left (M.simplexArrow_face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) z
        (le_refl (0 : Fin 1)))).symm.trans (M.left_simplexArrow _ _))
  right_arrow z := by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk]
    exact ((M.right_simplexArrow z (Fin.zero_le 1)).trans
      (M.right_simplexArrow z (le_refl (1 : Fin 2))).symm).trans
      ((congrArg Comma.right (M.simplexArrow_face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) z
        (le_refl (0 : Fin 1)))).symm.trans (M.right_simplexArrow _ _))
  arrow_σ x := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk]
    refine (M.simplexArrow_face (SimplexCategory.σ 0) x (Fin.zero_le 1)).trans ?_
    exact congrArg Arrow.mk ((M.marking x).functor.map_id 0)
  arrow_δ t := by
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine ⟨_, _, _, (M.marking t).functor.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)),
      (M.marking t).functor.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)), ?_, ?_, ?_⟩
    · exact M.simplexArrow_face (SimplexCategory.δ 2) t (Fin.zero_le 1)
    · exact M.simplexArrow_face (SimplexCategory.δ 0) t (Fin.zero_le 1)
    · exact (M.simplexArrow_face (SimplexCategory.δ 1) t (Fin.zero_le 1)).trans
        (congrArg Arrow.mk ((M.marking t).functor.map_comp _ _))

end MarkedFamilies

end BraidedDualizability.FFT

end
