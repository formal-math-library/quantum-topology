/-
The canonical morphism between an internal co-Hom acted on and the internal co-Hom into an object
acted on.
-/
import Canon.Lemmas.Links2.RightAction.Dual
import Canon.Published2.ModuleCategory.InternalCoHom.Functor

/-!
# Internal co-Homs and the action in the second variable

Let a monoidal category `B` act from the right on a category `M`. For objects `X`, `Y` of `M` and
`b` of `B` there is a canonical morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` of internal co-Homs. It is
natural and compatible with the tensor product and the unit of `B`.

* `Published2.InternalCoHom.actComparison`: the canonical morphism.
* `Published2.InternalCoHom.isIso_actComparison`: it is invertible if `b` has a right dual.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The canonical morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` for an object `b` of `B`: the morphism matched
with the coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩` acted on by `b`, which is a morphism from `Y ⊙ᵣ b` to
`X ⊙ᵣ (⟨X, Y⟩ ⊗ b)`. It is invertible if `b` has a right dual (`isIso_actComparison`).

See more: standard notion (the dual of the isomorphism Hom(M, X ⊗ N) ≅ X ⊗ Hom(M, N) of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.25)) -/
def actComparison {X Y : M} {b : B} (h : InternalCoHom B X Y) (h' : InternalCoHom B X (Y ⊙ᵣ b)) :
    h'.obj ⟶ h.obj ⊗ b :=
  (h'.homEquiv _).symm (h.coev ⊵ᵣ b ≫ (αᵣ X h.obj b).inv)

/-- The canonical morphism carries the coevaluation of `⟨X, Y ⊙ᵣ b⟩` to that of `⟨X, Y⟩` acted on by
`b`, which determines it. -/
@[reassoc (attr := simp)]
theorem coev_actComparison {X Y : M} {b : B} (h : InternalCoHom B X Y)
    (h' : InternalCoHom B X (Y ⊙ᵣ b)) :
    h'.coev ≫ X ⊴ᵣ actComparison h h' = h.coev ⊵ᵣ b ≫ (αᵣ X h.obj b).inv :=
  h'.coev_comp_homEquiv_symm _

/-- The canonical morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` is invertible if `b` has a right dual. -/
instance isIso_actComparison {X Y : M} {b : B} [HasRightDual b] (h : InternalCoHom B X Y)
    (h' : InternalCoHom B X (Y ⊙ᵣ b)) : IsIso (actComparison h h') := by
  let φ : Y ⟶ X ⊙ᵣ (h'.obj ⊗ bᘁ) :=
    TensorCat.actionRightUnit bᘁ b Y ≫ h'.coev ⊵ᵣ bᘁ ≫ (αᵣ X h'.obj bᘁ).inv
  let ν : h.obj ⟶ h'.obj ⊗ bᘁ := (h.homEquiv _).symm φ
  have hν : h.coev ≫ X ⊴ᵣ ν = φ := h.coev_comp_homEquiv_symm φ
  refine ⟨(tensorRightHomEquiv h.obj b bᘁ h'.obj).symm ν, h'.hom_ext ?_,
    (tensorRightHomEquiv h.obj b bᘁ (h.obj ⊗ b)).injective (h.hom_ext ?_)⟩
  · have h₁ : h.coev ⊵ᵣ b ≫ (αᵣ X h.obj b).inv ≫ X ⊴ᵣ (ν ▷ b) =
        φ ⊵ᵣ b ≫ (αᵣ X (h'.obj ⊗ bᘁ) b).inv := by
      rw [← hν]
      simp
    rw [actionHomRight_comp, coev_actComparison_assoc]
    change _ ≫ _ ≫ X ⊴ᵣ (ν ▷ b ≫ (α_ _ _ _).hom ≫ h'.obj ◁ ε_ b bᘁ ≫ (ρ_ h'.obj).hom) = _
    rw [actionHomRight_comp, reassoc_of% h₁]
    simp only [φ, comp_actionHomLeft, Category.assoc]
    have h₂ : TensorCat.actionRightUnit bᘁ b Y ⊵ᵣ b ≫ TensorCat.actionRightCounit bᘁ b _ = 𝟙 _ :=
      (TensorCat.actionRightAdjunction M b bᘁ).left_triangle_components Y
    rw [TensorCat.actionRightCounit_action, TensorCat.actionRightCounit_naturality,
      ← Category.assoc, h₂]
    simp
  · rw [tensorRightHomEquiv_naturality, Equiv.apply_symm_apply, actionHomRight_comp,
      reassoc_of% hν]
    change _ = h.coev ≫ X ⊴ᵣ ((ρ_ _).inv ≫ h.obj ◁ η_ b bᘁ ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ _)
    have h₂ : (αᵣ X h'.obj bᘁ).inv ≫ X ⊴ᵣ (actComparison h h' ▷ bᘁ) =
        (X ⊴ᵣ actComparison h h') ⊵ᵣ bᘁ ≫ (αᵣ X (h.obj ⊗ b) bᘁ).inv := by
      simp
    simp only [φ, Category.assoc, h₂, id_whiskerRight, Category.comp_id]
    rw [TensorCat.actionRightUnit_action, TensorCat.actionRightUnit_naturality_assoc,
      ← comp_actionHomLeft_assoc, coev_actComparison]
    simp only [comp_actionHomLeft, Category.assoc]

/-- The canonical morphism is natural in the object of `B`. -/
theorem map_comp_actComparison_right {X Y : M} {b b' : B} (h : InternalCoHom B X Y)
    (k : InternalCoHom B X (Y ⊙ᵣ b)) (k' : InternalCoHom B X (Y ⊙ᵣ b')) (f : b ⟶ b') :
    map k k' (𝟙 X) (Y ⊴ᵣ f) ≫ actComparison h k' = actComparison h k ≫ h.obj ◁ f :=
  k.hom_ext (by simp [action_exchange_assoc])

/-- The canonical morphism is natural in the second variable of the internal co-Hom. -/
theorem map_comp_actComparison_left {X Y Y' : M} {b : B} (h : InternalCoHom B X Y)
    (h' : InternalCoHom B X Y') (k : InternalCoHom B X (Y ⊙ᵣ b))
    (k' : InternalCoHom B X (Y' ⊙ᵣ b)) (f : Y ⟶ Y') :
    map k k' (𝟙 X) (f ⊵ᵣ b) ≫ actComparison h' k' = actComparison h k ≫ map h h' (𝟙 X) f ▷ b :=
  k.hom_ext (by
    have w : f ⊵ᵣ b ≫ h'.coev ⊵ᵣ b = h.coev ⊵ᵣ b ≫ (X ⊴ᵣ map h h' (𝟙 X) f) ⊵ᵣ b := by
      simp [← comp_actionHomLeft]
    simp [reassoc_of% w])

/-- The canonical morphisms are compatible with the tensor product of `B`. -/
theorem actComparison_tensor {X Y : M} {b b' : B} (h : InternalCoHom B X Y)
    (k : InternalCoHom B X (Y ⊙ᵣ b)) (k' : InternalCoHom B X ((Y ⊙ᵣ b) ⊙ᵣ b'))
    (l : InternalCoHom B X (Y ⊙ᵣ (b ⊗ b'))) :
    actComparison h l ≫ (α_ h.obj b b').inv =
      map l k' (𝟙 X) (αᵣ Y b b').hom ≫ actComparison k k' ≫ actComparison h k ▷ b' :=
  l.hom_ext (by
    have w : k.coev ⊵ᵣ b' ≫ (X ⊴ᵣ actComparison h k) ⊵ᵣ b' =
        (h.coev ⊵ᵣ b) ⊵ᵣ b' ≫ (αᵣ X h.obj b).inv ⊵ᵣ b' := by
      simp [← comp_actionHomLeft]
    simp [reassoc_of% w, actionHomRight_associator_inv])

/-- The canonical morphisms are compatible with the unit of `B`. -/
theorem map_comp_actComparison_unit {X Y : M} (h : InternalCoHom B X Y)
    (k : InternalCoHom B X (Y ⊙ᵣ 𝟙_ B)) :
    map h k (𝟙 X) (ρᵣ Y).inv ≫ actComparison h k = (ρ_ h.obj).inv :=
  h.hom_ext (by simp [actionHomRight_rightUnitor_inv])

end Published2.InternalCoHom
