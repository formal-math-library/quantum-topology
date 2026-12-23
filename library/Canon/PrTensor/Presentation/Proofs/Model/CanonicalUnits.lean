/-
Equality of level diagrams on one point.
-/
import Canon.PrTensor.Presentation.Proofs.Model.LevelComparison
import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence

/-!
# Level diagrams on one point

When the unit is free, a level diagram on a single point is determined by everything except its
associator, because instances of associativity with an empty colour follow from the unit
isomorphism, the symmetry and coherence.

* `BraidedDualizability.TensModel.LevelData.ext_of_heq_one`: the criterion.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

/-- An empty part of a splitting leaves the whole to the other part. -/
theorem IsColourSum.eq_of_isColourEmpty_left {E U W : Fin m → Bool} (s : IsColourSum E U W)
    (hE : IsColourEmpty E) : W = U :=
  funext fun x ↦ by rw [(s x).2, hE x, Bool.false_or]

namespace LevelData

/-- Level diagrams on one point with a freely generated unit and the same collages, products,
units, symmetries and unit isomorphisms are equal. -/
theorem ext_of_heq_one {L L' : LevelData k 1 P} (hL : L.IsUnitCollage)
    (collage : ∀ S, L.collage S = L'.collage S)
    (prod : ∀ {T U W : Fin 1 → Bool} (s : IsColourSum T U W), HEq (L.prod s) (L'.prod s))
    (one : ∀ {S : Fin 1 → Bool} (hS : IsColourEmpty S), HEq (L.one hS) (L'.one hS))
    (σ : ∀ {T U W : Fin 1 → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W) {i j : P}
      (h : i ≤ j), HEq (L.σ h₁ h₂ h) (L'.σ h₁ h₂ h))
    (υ : ∀ {E S : Fin 1 → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S) {i j : P}
      (h : i ≤ j), HEq (L.υ hE h₁ h) (L'.υ hE h₁ h)) : L = L' := by
  obtain ⟨c, pr, o, a, s, u, an, sn, un, ac, au, sc, su, uc, uu, ap, sh, ss, at₁⟩ := L
  obtain ⟨c', pr', o', a', s', u', an', sn', un', ac', au', sc', su', uc', uu', ap', sh', ss',
    at₁'⟩ := L'
  obtain rfl : c = c' := funext collage
  obtain rfl : @pr = @pr' := by
    funext T U W h
    exact eq_of_heq (prod h)
  obtain rfl : @o = @o' := by
    funext S h
    exact eq_of_heq (one h)
  obtain rfl : @s = @s' := by
    funext T U W h₁ h₂ i j h
    exact eq_of_heq (σ h₁ h₂ h)
  obtain rfl : @u = @u' := by
    funext E S hE h₁ i j h
    exact eq_of_heq (υ hE h₁ h)
  have first : ∀ {E T U TU UV W : Fin 1 → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E T TU)
      (h₂ : IsColourSum TU U W) (h₃ : IsColourSum T U UV) (h₄ : IsColourSum E UV W) {i j : P}
      (h : i ≤ j) X Y Z, (a h₁ h₂ h₃ h₄ h X Y Z).hom = (a' h₁ h₂ h₃ h₄ h X Y Z).hom := by
    intro E T U TU UV W hE h₁ h₂ h₃ h₄ i j h X Y Z
    obtain rfl : TU = T := h₁.eq_of_isColourEmpty_left hE
    obtain rfl : W = UV := h₄.eq_of_isColourEmpty_left hE
    have key := ((hL hE i j h).app_bijective _ _ _
      (((pr h₁).cocontinuous_right i j h Y).comp ((pr h₂).cocontinuous_right i j h Z))
      ((pr h₄).cocontinuous_right i j h ((pr h₃).obj h Y Z))).1
      (a₁ := ⟨fun X ↦ (a h₁ h₂ h₃ h₄ h X Y Z).hom, fun X X' t ↦ ?_⟩)
      (a₂ := ⟨fun X ↦ (a' h₁ h₂ h₃ h₄ h X Y Z).hom, fun X X' t ↦ ?_⟩) ?_
    · exact congr_app key X
    · change (((pr h₂).functor i j h).map (((pr h₁).functor i j h).map t |>.app Y)).app Z ≫ _ =
        _ ≫ (((pr h₄).functor i j h).map t).app _
      rw [CollageProduct.map_app, CollageProduct.map_app, CollageProduct.map_app, an,
        CollageProduct.map_id]
    · change (((pr h₂).functor i j h).map (((pr h₁).functor i j h).map t |>.app Y)).app Z ≫ _ =
        _ ≫ (((pr h₄).functor i j h).map t).app _
      rw [CollageProduct.map_app, CollageProduct.map_app, CollageProduct.map_app, an',
        CollageProduct.map_id]
    · change (a h₁ h₂ h₃ h₄ h _ Y Z).hom = (a' h₁ h₂ h₃ h₄ h _ Y Z).hom
      rw [← cancel_mono (u hE h₄ h _).hom, at₁, at₁']
  have middle : ∀ {T E V TU UV W : Fin 1 → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum T E TU)
      (h₂ : IsColourSum TU V W) (h₃ : IsColourSum E V UV) (h₄ : IsColourSum T UV W) {i j : P}
      (h : i ≤ j) X Y Z, (a h₁ h₂ h₃ h₄ h X Y Z).hom = (a' h₁ h₂ h₃ h₄ h X Y Z).hom := by
    intro T E V TU UV W hE h₁ h₂ h₃ h₄ i j h X Y Z
    obtain rfl : UV = V := h₃.eq_of_isColourEmpty_left hE
    obtain rfl : TU = T := h₁.symm.eq_of_isColourEmpty_left hE
    have e := sh h₁ h₂ h₃ h₄ h₄.symm h₁.symm h₂ (hE.sum W) h₂.symm h X Y Z
    have e' := sh' h₁ h₂ h₃ h₄ h₄.symm h₁.symm h₂ (hE.sum W) h₂.symm h X Y Z
    rw [first hE h₁.symm, first hE h₃] at e
    rw [← e', ← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at e
    exact e
  have last : ∀ {T U E TU UV W : Fin 1 → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum T U TU)
      (h₂ : IsColourSum TU E W) (h₃ : IsColourSum U E UV) (h₄ : IsColourSum T UV W) {i j : P}
      (h : i ≤ j) X Y Z, (a h₁ h₂ h₃ h₄ h X Y Z).hom = (a' h₁ h₂ h₃ h₄ h X Y Z).hom := by
    intro T U E TU UV W hE h₁ h₂ h₃ h₄ i j h X Y Z
    obtain rfl : W = TU := h₂.symm.eq_of_isColourEmpty_left hE
    obtain rfl : UV = U := h₃.symm.eq_of_isColourEmpty_left hE
    have e := sh (hE.sum T) h₁ h₁ h₂.symm h₂ (hE.sum T).symm h₃.symm h₄ h₃ h Z X Y
    have e' := sh' (hE.sum T) h₁ h₁ h₂.symm h₂ (hE.sum T).symm h₃.symm h₄ h₃ h Z X Y
    rw [first hE (hE.sum T), middle hE (hE.sum T).symm] at e
    rw [← e', cancel_epi, cancel_epi] at e
    exact e
  obtain rfl : @a = @a' := by
    funext T U V TU UV W h₁ h₂ h₃ h₄ i j h X Y Z
    refine Iso.ext ?_
    rcases IsColourEmpty.or_eq_const T with hT | rfl
    · exact first hT h₁ h₂ h₃ h₄ h X Y Z
    rcases IsColourEmpty.or_eq_const U with hU | rfl
    · exact middle hU h₁ h₂ h₃ h₄ h X Y Z
    exact absurd (h₁ 0).1 (by simp)
  rfl

end LevelData

end BraidedDualizability.TensModel

end
