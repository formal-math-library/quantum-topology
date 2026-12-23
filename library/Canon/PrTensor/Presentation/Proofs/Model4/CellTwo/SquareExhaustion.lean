import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EdgeExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentredToCentered
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneHomEq
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.RelativeBoxes

/-!
# Squares between two edges are centered bimodule categories

A plane on a square whose sides in the first direction are the constant planes of two braided
tensor categories and whose sides in the second are the planes of two central algebras is
equivalent, by a morphism that is the identity on the four sides, to the plane of a centered
bimodule category.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeHom_centeredPlane`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Canon.Bridge.PrTensorCells

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace PlaneHom

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']

/-- A morphism of planes moved along equalities of its ends. -/
theorem exists_heq_of_eq {A A' B B' : Plane k P Q} (hA : A = A') (hB : B = B') (F : PlaneHom A B) :
    ∃ F' : PlaneHom A' B', HEq F' F := by
  subst hA hB
  exact ⟨F, HEq.rfl⟩

/-- Equal morphisms have equal restrictions. -/
theorem restrict_heq {A A' B B' : Plane k P Q} (hA : A = A') (hB : B = B') {F : PlaneHom A B}
    {F' : PlaneHom A' B'} (h : HEq F F') (f : P' →o P) (e : Q' →o Q) :
    HEq (F.restrict f e) (F'.restrict f e) := by
  subst hA hB
  cases h
  rfl

/-- A morphism equal to an identity restricts to one equal to an identity. -/
theorem restrict_heq_id {A B W : Plane k P Q} (hA : A = W) (hB : B = W) {F : PlaneHom A B}
    (h : HEq F (PlaneHom.id W)) (f : P' →o P) (e : Q' →o Q) :
    HEq (F.restrict f e) (PlaneHom.id (W.restrict f e)) := by
  subst hA hB
  cases h
  rfl

/-- A morphism that is an identity over part of the first direction restricts to one that is an
identity there. -/
theorem restrict_row_heq_id {A B : Plane k P Q} {W : Plane k P' Q} {f : P' →o P}
    (hA : A.restrict f OrderHom.id = W) (hB : B.restrict f OrderHom.id = W) {F : PlaneHom A B}
    (h : HEq (F.restrict f OrderHom.id) (PlaneHom.id W)) (e : Q' →o Q) :
    HEq ((F.restrict OrderHom.id e).restrict f OrderHom.id)
      (PlaneHom.id (W.restrict OrderHom.id e)) :=
  restrict_heq_id hA hB h OrderHom.id e

/-- Equal morphisms have equal columns. -/
theorem col_heq {A A' B B' : Plane k P Q} (hA : A = A') (hB : B = B') {F : PlaneHom A B}
    {F' : PlaneHom A' B'} (h : HEq F F') {i j : P} (g : i ≤ j) :
    HEq (F.col i j g) (F'.col i j g) := by
  subst hA hB
  cases h
  rfl

end PlaneHom

/-- Equal collages have equal identities. -/
theorem collageHom_id_heq {Q : Type} [Preorder Q] {B B' : Collage k Q} (h : B = B') :
    HEq (CollageHom.id B) (CollageHom.id B') := by
  subst h
  rfl

variable {X Y : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg X Y}

open SimplexCategory in
/-- A plane on a square between the planes of two central algebras whose other sides are constant
is equivalent, relative to its four sides, to the plane of a centered bimodule category. -/
theorem exists_planeHom_centeredPlane (W : Plane k (Fin 2) (Fin 2))
    (hl : W.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id = objPlane X (Fin 2))
    (hr : W.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id = objPlane Y (Fin 2))
    (hs : W.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom = onePlane C)
    (ht : W.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom = onePlane D) :
    ∃ (M : PrTensor.CenteredBimod C D) (F : PlaneHom W (centeredCollage M).toPlane),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
        HEq (F.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane X (Fin 2))) ∧
          HEq (F.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id)
              (PlaneHom.id (objPlane Y (Fin 2))) ∧
            HEq (F.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom)
                (PlaneHom.id (onePlane C)) ∧
              HEq (F.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom)
                (PlaneHom.id (onePlane D)) := by
  rw [δ_one_eq_const] at hl hs ⊢
  rw [δ_zero_eq_const] at hr ht ⊢
  obtain ⟨V, rfl⟩ : ∃ V : Plane k (Fin 2) (Fin 2), W = V.transpose :=
    ⟨W.transpose, W.transpose_transpose.symm⟩
  rw [← Plane.transpose_restrict] at hl hr
  obtain ⟨F₀, hF₀⟩ := PlaneHom.exists_heq_id
    ((congrArg Plane.transpose hl.symm).trans (Plane.transpose_transpose _))
  obtain ⟨F₁, hF₁⟩ := PlaneHom.exists_heq_id
    ((congrArg Plane.transpose hr.symm).trans (Plane.transpose_transpose _))
  let N := V.centredCollage F₀ F₁ zero_le_one
  let H : PlaneHom N.toPlane V.transpose := V.comparePlane F₀ F₁ zero_le_one
  have : ∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence :=
    fun p q g i j h ↦ V.comparePlane_isEquivalence F₀ F₁ zero_le_one g h
  have hH₀ : HEq (H.restrict sourcePoint OrderHom.id) (PlaneHom.id (objPlane X (Fin 2))) :=
    (V.comparePlane_source F₀ F₁ zero_le_one).trans
      (hF₀.trans (PlaneHom.id_heq (Plane.transpose_transpose _)))
  have hH₁ : HEq (H.restrict targetPoint OrderHom.id) (PlaneHom.id (objPlane Y (Fin 2))) :=
    (V.comparePlane_target F₀ F₁ zero_le_one).trans
      (hF₁.trans (PlaneHom.id_heq (Plane.transpose_transpose _)))
  rw [Plane.transpose_restrict] at hl hr
  have key : ∀ (E : PrTensor.CentralAlg X Y) (e : Fin 1 →o Fin 2),
      V.transpose.restrict OrderHom.id e = onePlane E →
      ∃ (c : CentredCollage.Hom (N.restrict e) (centralCollage E))
        (_ : (N.restrict e).collage = (centralCollage E).collage),
        HEq c.hom (CollageHom.id (centralCollage E).collage) ∧
          HEq c.toPlaneHom (H.restrict OrderHom.id e) := by
    intro E e he
    have hN := (N.toPlane_restrict e).symm
    obtain ⟨K, hK⟩ := PlaneHom.exists_heq_of_eq hN he (H.restrict OrderHom.id e)
    have hK₀ : HEq (K.restrict sourcePoint OrderHom.id) (PlaneHom.id (objPlane X (Fin 1))) :=
      (PlaneHom.restrict_heq hN.symm he.symm hK _ _).trans
        (PlaneHom.restrict_row_heq_id N.toPlane_source hl hH₀ e)
    have hK₁ : HEq (K.restrict targetPoint OrderHom.id) (PlaneHom.id (objPlane Y (Fin 1))) :=
      (PlaneHom.restrict_heq hN.symm he.symm hK _ _).trans
        (PlaneHom.restrict_row_heq_id N.toPlane_target hr hH₁ e)
    obtain ⟨c, hc⟩ : ∃ c : CentredCollage.Hom (N.restrict e) (centralCollage E),
        c.toPlaneHom = K :=
      (CentredCollage.exists_toPlaneHom_eq K hK₀ hK₁).imp fun _ h ↦ h.2
    refine ⟨c, congrArg (fun V ↦ V.col 0 1 zero_le_one) he, ?_, (heq_of_eq hc).trans hK⟩
    refine (heq_of_eq (congrArg (fun T ↦ T.col 0 1 zero_le_one) hc)).trans ?_
    refine (PlaneHom.col_heq hN.symm he.symm hK zero_le_one).trans ?_
    exact collageHom_id_heq (congrArg (fun V ↦ V.col 0 1 zero_le_one) he)
  obtain ⟨c₀, e₀, hc₀, kc₀⟩ := key C sourcePoint hs
  obtain ⟨c₁, e₁, hc₁, kc₁⟩ := key D targetPoint ht
  obtain ⟨M, T, hT, hT₀, hT₁⟩ :=
    exists_centeredCollage_equivalence N e₀ e₁ c₀ c₁ hc₀ hc₁
  have := T.isEquivalence_toPlaneHom hT
  have hG₀ : HEq (T.toPlaneHom.restrict OrderHom.id sourcePoint)
      (H.restrict OrderHom.id sourcePoint) :=
    (T.toPlaneHom_restrict sourcePoint).symm.trans
      ((CentredCollage.Hom.toPlaneHom_heq rfl (centeredCollage_source M) hT₀).trans kc₀)
  have hG₁ : HEq (T.toPlaneHom.restrict OrderHom.id targetPoint)
      (H.restrict OrderHom.id targetPoint) :=
    (T.toPlaneHom_restrict targetPoint).symm.trans
      ((CentredCollage.Hom.toPlaneHom_heq rfl (centeredCollage_target M) hT₁).trans kc₁)
  have hM₀ : V.transpose.restrict OrderHom.id sourcePoint =
      (centeredCollage M).toPlane.restrict OrderHom.id sourcePoint :=
    hs.trans ((congrArg CentredCollage.toPlane (centeredCollage_source M)).symm.trans
      ((centeredCollage M).toPlane_restrict sourcePoint))
  have hM₁ : V.transpose.restrict OrderHom.id targetPoint =
      (centeredCollage M).toPlane.restrict OrderHom.id targetPoint :=
    ht.trans ((congrArg CentredCollage.toPlane (centeredCollage_target M)).symm.trans
      ((centeredCollage M).toPlane_restrict targetPoint))
  obtain ⟨F, hF, hid⟩ := PlaneHom.exists_equivalence_id_boxes H T.toPlaneHom
    (ι := Fin 2 ⊕ Fin 2) (sideMapP (κ := Fin 2) (fun i : Fin 2 ↦ i))
    (sideMapQ (ι := Fin 2) (fun i : Fin 2 ↦ i))
    (fun t ↦ by
      rcases t with i | i <;> fin_cases i
      exacts [hM₀, hM₁, hl.trans (centeredCollage M).toPlane_source.symm,
        hr.trans (centeredCollage M).toPlane_target.symm])
    (fun t ↦ by
      rcases t with i | i <;> fin_cases i
      exacts [hG₀.symm, hG₁.symm, hH₀.trans (heq_of_eq rfl), hH₁.trans (heq_of_eq rfl)])
  refine ⟨M, F, hF, (hid (.inr 0)).trans ?_, (hid (.inr 1)).trans ?_, (hid (.inl 0)).trans ?_,
    (hid (.inl 1)).trans ?_⟩
  exacts [PlaneHom.id_heq hl, PlaneHom.id_heq hr, PlaneHom.id_heq hs, PlaneHom.id_heq ht]

end BraidedDualizability.BrTensModel

end
