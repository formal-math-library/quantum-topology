import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareExhaustion

/-!
# Central algebras and centered bimodule categories with prescribed sides

Morphisms from the planes of two braided tensor categories to the ends of a plane on an edge extend
to an equivalence from the plane of a central algebra. Morphisms to the four sides of a plane on a
square, equal at the corners, extend to an equivalence from the plane of a centered bimodule
category.

## Main results

* `BraidedDualizability.BrTensModel.exists_onePlane_equivalence`: edges.
* `BraidedDualizability.BrTensModel.exists_centeredPlane_equivalence`: squares.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace PlaneHom

variable {P Q : Type} [Preorder P] [Preorder Q] {A B Z : Plane k P Q}

/-- Composition with a morphism that is an identity over some boxes changes nothing there. -/
theorem comp_restrict_heq {P' Q' : Type} [Preorder P'] [Preorder Q'] (F : PlaneHom A B)
    (G : PlaneHom B Z) {f : P' →o P} {e : Q' →o Q} (hAB : A.restrict f e = B.restrict f e)
    (hF : HEq (F.restrict f e) (PlaneHom.id (A.restrict f e))) :
    HEq ((F.comp G).restrict f e) (G.restrict f e) := by
  have key : ∀ {V W U : Plane k P' Q'} (E : PlaneHom V W) (T : PlaneHom W U), V = W →
      HEq E (PlaneHom.id V) → HEq (E.comp T) T := by
    rintro V _ U E T rfl hE
    cases hE
    exact heq_of_eq T.id_comp
  exact key (F.restrict f e) (G.restrict f e) hAB hF

/-- The composite of two morphisms that are equivalences on every box is one. -/
theorem isEquivalence_comp {F : PlaneHom A B} {G : PlaneHom B Z}
    (hF : ∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence)
    (hG : ∀ p q g i j h, ((G.row p q g).app i j h).IsEquivalence) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j) : (((F.comp G).row p q g).app i j h).IsEquivalence :=
  inferInstanceAs ((F.row p q g).app i j h ⋙ (G.row p q g).app i j h).IsEquivalence

/-- Two equivalences out of a plane, the first of which is an identity on families of boxes, give
an equivalence between their targets with the restrictions of the second to these boxes. -/
theorem exists_equivalence_eq_boxes (H : PlaneHom A Z) (G : PlaneHom A B)
    (hH : ∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence)
    (hG : ∀ p q g i j h, ((G.row p q g).app i j h).IsEquivalence) {ι : Type} {P' Q' : ι → Type}
    [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)] (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
    (hAZ : ∀ t, A.restrict (f t) (e t) = Z.restrict (f t) (e t))
    (hid : ∀ t, HEq (H.restrict (f t) (e t)) (PlaneHom.id (A.restrict (f t) (e t)))) :
    ∃ F : PlaneHom Z B, (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, HEq (F.restrict (f t) (e t)) (G.restrict (f t) (e t)) := by
  have : ∀ p q g i j h, (((PlaneHom.id A).row p q g).app i j h).IsEquivalence :=
    fun p q g i j h ↦ inferInstanceAs (𝟭 (A.Cell i j h p q g)).IsEquivalence
  obtain ⟨K, hK, hKid⟩ := exists_equivalence_id_boxes H (PlaneHom.id A) f e
    (fun t ↦ (hAZ t).symm) hid
  exact ⟨K.comp G, isEquivalence_comp hK hG, fun t ↦ comp_restrict_heq K G (hAZ t).symm (hKid t)⟩

end PlaneHom

open SimplexCategory in
/-- A plane on an edge with morphisms from the planes of two braided tensor categories to its ends
receives an equivalence from the plane of a central algebra that extends these two. -/
theorem exists_onePlane_equivalence {X Y : PrTensor.BrTensCat k} (B : Plane k (Fin 2) (Fin 1))
    (e₀ : PlaneHom (objPlane X (Fin 1)) (B.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id))
    (e₁ : PlaneHom (objPlane Y (Fin 1)) (B.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id)) :
    ∃ (C : PrTensor.CentralAlg X Y) (F : PlaneHom (onePlane C) B),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
        HEq (F.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id) e₀ ∧
          HEq (F.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id) e₁ := by
  have key := exists_planeHom_onePlane (X := X) (Y := Y)
  have hC := onePlane_source (X := X) (Y := Y)
  have hC' := onePlane_target (X := X) (Y := Y)
  revert e₀ e₁
  rw [δ_one_eq_const, δ_zero_eq_const] at *
  intro e₀ e₁
  let V : Fin 2 → Plane k (Fin 1) (Fin 1)
    | 0 => objPlane X (Fin 1)
    | 1 => objPlane Y (Fin 1)
  let H : ∀ j : Fin 2, PlaneHom (V j) (B.restrict (OrderHom.const (Fin 1) j) OrderHom.id)
    | 0 => e₀
    | 1 => e₁
  obtain ⟨A, G, hG, -, hA⟩ := Plane.exists_pullback_sides (κ := Fin 0) (b := Fin.elim0)
    Function.injective_id (fun i ↦ i.elim0) (fun i ↦ i.elim0) V (fun i ↦ i.elim0) H
    fun i ↦ i.elim0
  obtain ⟨C, T, hT, h₀, h₁⟩ := key A (hA 0).1 (hA 1).1
  obtain ⟨F, hF, hFG⟩ := PlaneHom.exists_equivalence_eq_boxes T G hT hG (ι := Fin 2)
    (fun j ↦ OrderHom.const (Fin 1) j) (fun _ ↦ OrderHom.id)
    (fun j ↦ by
      fin_cases j
      exacts [(hA 0).1.trans (hC C).symm, (hA 1).1.trans (hC' C).symm])
    (fun j ↦ by
      fin_cases j
      exacts [h₀.trans (PlaneHom.id_heq (hA 0).1.symm), h₁.trans (PlaneHom.id_heq (hA 1).1.symm)])
  exact ⟨C, F, hF, (hFG 0).trans (hA 0).2, (hFG 1).trans (hA 1).2⟩

open SimplexCategory in
/-- A plane on a square with morphisms from the planes of two braided tensor categories and of two
central algebras to its sides, equal at the corners, receives an equivalence from the plane of a
centered bimodule category that extends these four. -/
theorem exists_centeredPlane_equivalence {X Y : PrTensor.BrTensCat k}
    {C D : PrTensor.CentralAlg X Y} (B : Plane k (Fin 2) (Fin 2))
    (e₀ : PlaneHom (objPlane X (Fin 2)) (B.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id))
    (e₁ : PlaneHom (objPlane Y (Fin 2)) (B.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id))
    (f₀ : PlaneHom (onePlane C) (B.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom))
    (f₁ : PlaneHom (onePlane D) (B.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom))
    (h₀₀ : HEq (f₀.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id)
      (e₀.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom))
    (h₀₁ : HEq (f₀.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id)
      (e₁.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom))
    (h₁₀ : HEq (f₁.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id)
      (e₀.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom))
    (h₁₁ : HEq (f₁.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id)
      (e₁.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom)) :
    ∃ (M : PrTensor.CenteredBimod C D) (F : PlaneHom (centeredCollage M).toPlane B),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
        HEq (F.restrict (δ (1 : Fin 2)).toOrderHom OrderHom.id) e₀ ∧
          HEq (F.restrict (δ (0 : Fin 2)).toOrderHom OrderHom.id) e₁ ∧
            HEq (F.restrict OrderHom.id (δ (1 : Fin 2)).toOrderHom) f₀ ∧
              HEq (F.restrict OrderHom.id (δ (0 : Fin 2)).toOrderHom) f₁ := by
  have key := exists_planeHom_centeredPlane (C := C) (D := D)
  have hC := fun E : PrTensor.CentralAlg X Y ↦ onePlane_source E
  have hC' := fun E : PrTensor.CentralAlg X Y ↦ onePlane_target E
  revert e₀ e₁ f₀ f₁
  rw [δ_one_eq_const, δ_zero_eq_const] at *
  intro e₀ e₁ f₀ f₁ h₀₀ h₀₁ h₁₀ h₁₁
  let V : Fin 2 → Plane k (Fin 1) (Fin 2)
    | 0 => objPlane X (Fin 2)
    | 1 => objPlane Y (Fin 2)
  let H : ∀ j : Fin 2, PlaneHom (V j) (B.restrict (OrderHom.const (Fin 1) j) OrderHom.id)
    | 0 => e₀
    | 1 => e₁
  let U : Fin 2 → Plane k (Fin 2) (Fin 1)
    | 0 => onePlane C
    | 1 => onePlane D
  let G : ∀ j : Fin 2, PlaneHom (U j) (B.restrict OrderHom.id (OrderHom.const (Fin 1) j))
    | 0 => f₀
    | 1 => f₁
  obtain ⟨A, S, hS, hU, hV⟩ := Plane.exists_pullback_sides (a := fun j : Fin 2 ↦ j)
    (b := fun j : Fin 2 ↦ j) (fun _ _ h ↦ h) (fun _ _ h ↦ h) U V G H
    (fun i j ↦ by
      fin_cases i <;> fin_cases j
      exacts [⟨hC C, h₀₀⟩, ⟨hC' C, h₀₁⟩, ⟨hC D, h₁₀⟩, ⟨hC' D, h₁₁⟩])
  obtain ⟨M, T, hT, hT₀, hT₁, hT₂, hT₃⟩ := key A (hV 0).1 (hV 1).1 (hU 0).1 (hU 1).1
  obtain ⟨F, hF, hFS⟩ := PlaneHom.exists_equivalence_eq_boxes T S hT hS (ι := Fin 2 ⊕ Fin 2)
    (sideMapP (κ := Fin 2) fun i : Fin 2 ↦ i) (sideMapQ (ι := Fin 2) fun i : Fin 2 ↦ i)
    (fun t ↦ by
      rcases t with i | i <;> fin_cases i
      · refine (hU 0).1.trans (Eq.trans ?_ ((centeredCollage M).toPlane_restrict sourcePoint))
        exact (congrArg CentredCollage.toPlane (centeredCollage_source M)).symm
      · refine (hU 1).1.trans (Eq.trans ?_ ((centeredCollage M).toPlane_restrict targetPoint))
        exact (congrArg CentredCollage.toPlane (centeredCollage_target M)).symm
      · exact (hV 0).1.trans (centeredCollage M).toPlane_source.symm
      · exact (hV 1).1.trans (centeredCollage M).toPlane_target.symm)
    (fun t ↦ by
      rcases t with i | i <;> fin_cases i
      exacts [hT₂.trans (PlaneHom.id_heq (hU 0).1.symm), hT₃.trans (PlaneHom.id_heq (hU 1).1.symm),
        hT₀.trans (PlaneHom.id_heq (hV 0).1.symm), hT₁.trans (PlaneHom.id_heq (hV 1).1.symm)])
  exact ⟨M, F, hF, (hFS (.inr 0)).trans (hV 0).2, (hFS (.inr 1)).trans (hV 1).2,
    (hFS (.inl 0)).trans (hU 0).2, (hFS (.inl 1)).trans (hU 1).2⟩

end BraidedDualizability.BrTensModel

end
