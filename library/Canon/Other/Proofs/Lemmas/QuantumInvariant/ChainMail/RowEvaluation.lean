import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.BlockEvaluation

/-!
# Evaluation of a row of bundles closed by functionals

A row of bundles is closed by a functional on each bundle. Closing does not see the crossings of
whole bundles, so sorting the bundles leaves the closed value alone.

## Main definitions

* `Canon.ChainMail.closeRow`: a row of bundles closed by one functional on each.

## Main result

* `Canon.ChainMail.eval_sortBundles_comp_closeRow`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

open SlicedTangle

universe v u w w' z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  (F : κ → C)

variable {s s' t t' u : List (TangleEnd κ)}

theorem padRight_comp_closeEnds (f : endsObject F s' ⟶ endsObject F s)
    (φ : endsObject F s ⟶ 𝟙_ C) (ψ : endsObject F t ⟶ 𝟙_ C) :
    padRight F f t ≫ closeEnds F φ ψ = closeEnds F (f ≫ φ) ψ := by
  simp [closeEnds, padRight, tensorHom_def]

theorem closeEnds_nil (ψ : endsObject F t ⟶ 𝟙_ C) :
    closeEnds F (𝟙 (endsObject F [])) ψ = ψ := by
  change (λ_ (endsObject F t)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom = ψ
  simp

theorem closeEnds_eqToHom (h : t' = t) (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) :
    closeEnds F φ (eqToHom (congrArg (endsObject F) h) ≫ ψ) =
      eqToHom (congrArg (endsObject F) (congrArg (s ++ ·) h)) ≫ closeEnds F φ ψ := by
  subst h; simp

theorem closeEnds_assoc (φ : endsObject F s ⟶ 𝟙_ C) (ψ : endsObject F t ⟶ 𝟙_ C)
    (χ : endsObject F u ⟶ 𝟙_ C) :
    closeEnds F (closeEnds F φ ψ) χ =
      eqToHom (congrArg (endsObject F) (List.append_assoc s t u)) ≫
        closeEnds F φ (closeEnds F ψ χ) := by
  have h := tensorListAppendIso_assoc (endObject F) s t u
  have k : ∀ {X Y Z W : C} (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) (χ : Z ⟶ 𝟙_ C) (i : W ⟶ Y ⊗ Z),
      X ◁ i ≫ (α_ X Y Z).inv ≫ (((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ χ) ≫ (λ_ (𝟙_ C)).hom =
        (f ⊗ₘ (i ≫ (g ⊗ₘ χ) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := fun {X Y Z W} f g χ i => by
    rw [show (f ⊗ₘ (i ≫ (g ⊗ₘ χ) ≫ (λ_ (𝟙_ C)).hom)) =
          X ◁ i ≫ (f ⊗ₘ (g ⊗ₘ χ)) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom by simp [← id_tensorHom],
      show (((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ χ) =
          ((f ⊗ₘ g) ⊗ₘ χ) ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_assoc]
    monoidal
  calc closeEnds F (closeEnds F φ ψ) χ
      = ((tensorListAppendIso _ (s ++ t) u).hom ≫
          (tensorListAppendIso _ s t).hom ▷ endsObject F u) ≫
          (((φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ χ) ≫ (λ_ (𝟙_ C)).hom := by
        simp [closeEnds, tensorHom_def, Category.assoc]
    _ = _ := by
        rw [h]
        simp only [closeEnds, Category.assoc]
        rw [k]

variable {β : Type z} (ends : β → List (TangleEnd κ))
  (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C)

/-- A row of bundles closed by one functional on each. -/
def closeRow : ∀ L : List β, endsObject F (L.flatMap ends) ⟶ 𝟙_ C
  | [] => 𝟙 (𝟙_ C)
  | x :: L => closeEnds F (φ x) (closeRow L)

theorem closeRow_congr {L L' : List β} (h : L = L') :
    eqToHom (congrArg (endsObject F) (congrArg (List.flatMap ends) h)) ≫
      closeRow F ends φ L' = closeRow F ends φ L := by
  subst h; simp

theorem closeRow_append : ∀ A B : List β,
    closeEnds F (closeRow F ends φ A) (closeRow F ends φ B) =
      eqToHom (congrArg (endsObject F) List.flatMap_append.symm) ≫
        closeRow F ends φ (A ++ B)
  | [], B => by
    refine (closeEnds_nil F _).trans ?_
    simp
  | x :: A, B => by
    refine (closeEnds_assoc F (φ x) (closeRow F ends φ A) (closeRow F ends φ B)).trans ?_
    rw [closeRow_append A B, closeEnds_eqToHom F List.flatMap_append.symm, eqToHom_trans_assoc]
    rfl

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- Functionals do not see a crossing of whole bundles. -/
theorem eval_crossBundles_comp_closeEnds (o : Bool) (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) :
    (crossBundles o s t : SlicedTangle κ Coupon _ _).eval F G ≫ closeEnds F ψ φ =
      closeEnds F φ ψ := by
  rw [crossBundles, eval_crossingDiagram]
  simp only [closeEnds, Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg ((tensorListAppendIso _ s t).hom ≫ ·) ?_
  cases o
  · rw [overUnder, ← Category.assoc, ← BraidedCategory.braiding_inv_naturality, Category.assoc,
      braiding_inv_tensorUnit_left]
    simp [unitors_equal, unitors_inv_equal]
  · rw [overUnder, ← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
      braiding_tensorUnit_left]
    simp [unitors_equal]

/-- Sorting the bundles of a row leaves its closed value alone. -/
theorem eval_sortBundles_comp_closeRow [DecidableEq β] : ∀ (L L' : List β) (h : L.Perm L'),
    (sortBundles ends L L' h : SlicedTangle κ Coupon _ _).eval F G ≫ closeRow F ends φ L' =
      closeRow F ends φ L
  | L, [], h => by
    rw [sortBundles, eval_copy, eval_id]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc]
    exact closeRow_congr F ends φ h.eq_nil
  | L, x :: L', h => by
    have hx : x ∈ L := h.mem_iff.2 List.mem_cons_self
    set A := L.take (L.idxOf x)
    set B := L.drop (L.idxOf x + 1)
    rw [sortBundles, eval_comp, eval_copy, eval_copy, eval_whiskerRight, eval_whiskerLeft,
      closeRow]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, padLeft_closeEnds, eval_sortBundles_comp_closeRow, Category.assoc,
      Category.assoc]
    have e : closeRow F ends φ (A ++ B) =
        eqToHom (congrArg (endsObject F) List.flatMap_append) ≫
          closeEnds F (closeRow F ends φ A) (closeRow F ends φ B) := by
      rw [closeRow_append, eqToHom_trans_assoc]
      simp
    rw [e, closeEnds_eqToHom F List.flatMap_append]
    simp only [eqToHom_trans_assoc]
    rw [← closeEnds_assoc F (φ x) (closeRow F ends φ A) (closeRow F ends φ B)]
    rw [padRight_comp_closeEnds, eval_crossBundles_comp_closeEnds, closeEnds_assoc,
      eqToHom_trans_assoc]
    change eqToHom _ ≫ closeEnds F (closeRow F ends φ A) (closeRow F ends φ (x :: B)) = _
    rw [closeRow_append, eqToHom_trans_assoc]
    exact closeRow_congr F ends φ (eq_take_cons_drop hx)

end Canon.ChainMail
