import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneCompare

/-!
# Planes between constant planes are planes of centred collages

A plane on an edge and a preorder whose sides are the constant planes of two braided categories is
equivalent, by a morphism that is the identity on both sides, to the plane of a centred collage of
these categories: that of its middle column.

## Main results

* `BraidedDualizability.BrTensModel.Plane.comparePlane_source`,
  `BraidedDualizability.BrTensModel.Plane.comparePlane_target`: the comparison on the two sides;
* `BraidedDualizability.BrTensModel.Plane.exists_centred_of_sides`: the centred collage.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace PlaneHom

/-- Equal planes have a morphism that is the identity, also when transposed. -/
theorem exists_heq_id {P : Type} [Preorder P] {A B : Plane k P Q} (h : A = B) :
    ∃ F : PlaneHom A B, HEq F.transpose (id A.transpose) := by
  subst h
  exact ⟨id A, heq_of_eq (transpose_id A)⟩

/-- Equal planes have equal identities. -/
theorem id_heq {P : Type} [Preorder P] {A B : Plane k P Q} (h : A = B) :
    HEq (id A) (id B) := by
  subst h
  rfl

end PlaneHom

namespace Plane

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q (Fin 2))
  (F : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) 0)))
  (G : PlaneHom (braidedPlane A' Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) 1)))
  (h : (0 : Fin 2) ≤ 1)

/-- Over the first vertex the comparison is the given morphism. -/
theorem comparePlane_source :
    HEq ((V.comparePlane F G h).restrict (OrderHom.const (Fin 1) 0) OrderHom.id) F.transpose := by
  refine PlaneHom.heq_of_heq (transpose_transpose (braidedPlane _ Q)).symm
    (transpose_restrict _ _ _).symm (fun p q g ↦ heq_of_eq ?_) ?_ ?_
  · refine CollageHom.ext_of_comparisons (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_) ?_ ?_
    · fin_cases i; fin_cases j; rfl
    · intro i j l e e' X Y; fin_cases i; fin_cases j; fin_cases l; exact HEq.rfl
    · intro i; fin_cases i; exact HEq.rfl
  · intro p q r g g' i j e X Y X' Y' hX hY
    fin_cases i; fin_cases j; cases eq_of_heq hX; cases eq_of_heq hY; exact HEq.rfl
  · intro p i j e; fin_cases i; fin_cases j; exact HEq.rfl

/-- Over the second vertex the comparison is the given morphism. -/
theorem comparePlane_target :
    HEq ((V.comparePlane F G h).restrict (OrderHom.const (Fin 1) 1) OrderHom.id) G.transpose := by
  refine PlaneHom.heq_of_heq (transpose_transpose (braidedPlane _ Q)).symm
    (transpose_restrict _ _ _).symm (fun p q g ↦ heq_of_eq ?_) ?_ ?_
  · refine CollageHom.ext_of_comparisons (funext fun i ↦ funext fun j ↦ funext fun e ↦ ?_) ?_ ?_
    · fin_cases i; fin_cases j; rfl
    · intro i j l e e' X Y; fin_cases i; fin_cases j; fin_cases l; exact HEq.rfl
    · intro i; fin_cases i; exact HEq.rfl
  · intro p q r g g' i j e X Y X' Y' hX hY
    fin_cases i; fin_cases j; cases eq_of_heq hX; cases eq_of_heq hY; exact HEq.rfl
  · intro p i j e; fin_cases i; fin_cases j; exact HEq.rfl

/-- A plane whose sides are constant planes of two braided categories receives, from the plane of
a centred collage on its middle column, an equivalence that is the identity on both sides. -/
theorem exists_centred_of_sides (W : Plane k (Fin 2) Q)
    (hl : W.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id = braidedPlane A Q)
    (hr : W.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id = braidedPlane A' Q) :
    ∃ (M : CentredCollage k Q A.Obj A'.Obj) (H : PlaneHom M.toPlane W),
      M.collage = W.col 0 1 zero_le_one ∧
        (∀ p q g i j e, ((H.row p q g).app i j e).IsEquivalence) ∧
          HEq (H.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
              (PlaneHom.id (braidedPlane A Q)) ∧
            HEq (H.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
              (PlaneHom.id (braidedPlane A' Q)) := by
  rw [SimplexCategory.δ_one_eq_const] at hl ⊢
  rw [SimplexCategory.δ_zero_eq_const] at hr ⊢
  obtain ⟨V, rfl⟩ : ∃ V : Plane k Q (Fin 2), W = V.transpose :=
    ⟨W.transpose, W.transpose_transpose.symm⟩
  rw [← transpose_restrict] at hl hr
  obtain ⟨F, hF⟩ := PlaneHom.exists_heq_id
    ((congrArg transpose hl.symm).trans (transpose_transpose _))
  obtain ⟨G, hG⟩ := PlaneHom.exists_heq_id
    ((congrArg transpose hr.symm).trans (transpose_transpose _))
  exact ⟨V.centredCollage F G zero_le_one, V.comparePlane F G zero_le_one, rfl,
    fun p q g i j e ↦ V.comparePlane_isEquivalence F G zero_le_one g e,
    (V.comparePlane_source F G zero_le_one).trans
      (hF.trans (PlaneHom.id_heq (transpose_transpose _))),
    (V.comparePlane_target F G zero_le_one).trans
      (hG.trans (PlaneHom.id_heq (transpose_transpose _)))⟩

end Plane

end BraidedDualizability.BrTensModel

end
