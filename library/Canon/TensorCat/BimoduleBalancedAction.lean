/-
The two action functors of a bimodule category, as balanced functors of bimodule categories.
-/
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.BimoduleBalanced

/-!
# The action functors as balanced functors of bimodule categories

Let `M` be an `A`–`B`-bimodule category. The left action `A × M → M` is an `A`-balanced
functor (`TensorCat.BalancedFunctor.ofLeftAction`), and it commutes with the outer actions:
with the left action of `A` on itself through the associator of the action, and with the
right action of `B` on `M` through the middle associator. The right action `M × B → M`
is treated in the same way. These are the balanced functors of bimodule categories that
exhibit the unit laws of the composition of bimodule categories.

* `TensorCat.BalancedFunctor.ofLeftAction.leftLinear`,
  `TensorCat.BalancedFunctor.ofLeftAction.rightLinear`,
  `TensorCat.BalancedFunctor.ofRightAction.leftLinear`,
  `TensorCat.BalancedFunctor.ofRightAction.rightLinear`: the linear structures of the
  functors of one variable of the two action functors.
* `TensorCat.BalancedFunctor.isBimoduleBalanced_ofLeftAction`,
  `TensorCat.BalancedFunctor.isBimoduleBalanced_ofRightAction`: with these, the action
  functors are balanced functors of bimodule categories.
* `TensorCat.BalancedFunctor.ofLeftAction.bimoduleStructure`,
  `TensorCat.BalancedFunctor.ofRightAction.bimoduleStructure`: the resulting bimodule
  structures of the two action functors.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section

variable (k : Type w) [Field k]
variable (A B : Type u) [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B]
variable (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

namespace BalancedFunctor

open BimoduleCategory

section LeftAction

variable [Preadditive A] [Linear k A]
  (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M))

omit [Preadditive A] [Linear k A] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [BimoduleCategory A B M] in
/-- The associator `(a ⊗ a') ⊙ₗ m ≅ a ⊙ₗ (a' ⊙ₗ m)` of a left action is natural in `a` and in
`a'`, and it is compatible with the associator of `A` and with the unitors. -/
theorem ofLeftAction.leftLinear_aux (m : M) :
    (∀ {a₁ a₂ : A} (f : a₁ ⟶ a₂) (a' : A),
        (f ▷ a') ⊵ₗ m ≫ (αₗ a₂ a' m).hom = (αₗ a₁ a' m).hom ≫ f ⊵ₗ (a' ⊙ₗ m)) ∧
      (∀ (a : A) {a₁ a₂ : A} (f : a₁ ⟶ a₂),
        (a ◁ f) ⊵ₗ m ≫ (αₗ a a₂ m).hom = (αₗ a a₁ m).hom ≫ a ⊴ₗ f ⊵ₗ m) ∧
      (∀ a a' a'' : A, (αₗ (a ⊗ a') a'' m).hom ≫ (αₗ a a' (a'' ⊙ₗ m)).hom =
        (α_ a a' a'').hom ⊵ₗ m ≫ (αₗ a (a' ⊗ a'') m).hom ≫ a ⊴ₗ (αₗ a' a'' m).hom) ∧
      ∀ a : A, (αₗ (𝟙_ A) a m).hom ≫ (λₗ (a ⊙ₗ m)).hom = (λ_ a).hom ⊵ₗ m :=
  ⟨fun f a' => by simp, fun a _ _ f => by simp,
    fun a a' a'' => by rw [MonoidalLeftAction.associator_actionHom],
    fun a => by rw [MonoidalLeftAction.leftUnitor_actionHom]⟩

/-- For an object `m` of a category `M` on which `A` acts from the left, the functor
`a ↦ a ⊙ₗ m` from `A` to `M` is left `A`-linear: its lineator
`(a ⊗ a') ⊙ₗ m ≅ a ⊙ₗ (a' ⊙ₗ m)` is the associator of the action. -/
instance ofLeftAction.leftLinear (m : M) :
    Functor.LeftLinear ((ofLeftAction k A M h).functor.flip.obj m) A :=
  have h₁ := ofLeftAction.leftLinear_aux A M m
  have h₂ := leftLineator_inv_laws ((ofLeftAction k A M h).functor.flip.obj m)
    (fun a a' => αₗ a a' m) h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  { μₗ := fun a a' => (αₗ a a' m).inv
    δₗ := fun a a' => (αₗ a a' m).hom
    δₗ_naturality_left := h₁.1
    δₗ_naturality_right := h₁.2.1
    δₗ_associativity := h₁.2.2.1
    δₗ_unitality_inv := h₂.1
    μₗ_naturality_left := h₂.2.1
    μₗ_naturality_right := h₂.2.2.1
    μₗ_associativity := h₂.2.2.2.1
    μₗ_unitality := h₂.2.2.2.2
    μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ }

omit [Preadditive A] [Linear k A] [Preadditive M] [Linear k M] in
/-- The inverse `a ⊙ₗ (m ⊙ᵣ b) ≅ (a ⊙ₗ m) ⊙ᵣ b` of the middle associator of a bimodule
category is natural in `b` and in `m`, and it is compatible with the associator and the
unitor of the right action. -/
theorem ofLeftAction.rightLinear_aux (a : A) :
    (∀ (m : M) {β β' : B} (f : β ⟶ β'),
        a ⊴ₗ (m ⊴ᵣ f) ≫ (middleAssocIso a m β').inv =
          (middleAssocIso a m β).inv ≫ (a ⊙ₗ m) ⊴ᵣ f) ∧
      (∀ {m m' : M} (f : m ⟶ m') (β : B),
        a ⊴ₗ (f ⊵ᵣ β) ≫ (middleAssocIso a m' β).inv =
          (middleAssocIso a m β).inv ≫ (a ⊴ₗ f) ⊵ᵣ β) ∧
      (∀ (m : M) (β β' : B),
        (middleAssocIso a m (β ⊗ β')).inv ≫ (αᵣ (a ⊙ₗ m) β β').hom =
          a ⊴ₗ (αᵣ m β β').hom ≫ (middleAssocIso a (m ⊙ᵣ β) β').inv ≫
            (middleAssocIso a m β).inv ⊵ᵣ β') ∧
      ∀ m : M, (middleAssocIso a m (𝟙_ B)).inv ≫ (ρᵣ (a ⊙ₗ m)).hom = a ⊴ₗ (ρᵣ m).hom := by
  refine ⟨fun m {β β'} f => ?_, fun {m m'} f β => ?_, fun m β β' => ?_, fun m => ?_⟩
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa using (middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) f).symm
  · rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa using (middleAssocIso_hom_naturality (𝟙 a) f (𝟙 β)).symm
  · rw [Iso.inv_comp_eq, ← Category.assoc, pentagon_right]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  · rw [Iso.inv_comp_eq, triangle_right]

/-- For an object `a` of `A`, the functor `m ↦ a ⊙ₗ m` on an `A`–`B`-bimodule category `M`
is right `B`-linear: its lineator `a ⊙ₗ (m ⊙ᵣ b) ≅ (a ⊙ₗ m) ⊙ᵣ b` is the inverse of the
middle associator. -/
instance ofLeftAction.rightLinear (a : A) :
    Functor.RightLinear ((ofLeftAction k A M h).functor.obj a) B :=
  have h₁ := ofLeftAction.rightLinear_aux A B M a
  have h₂ := rightLineator_inv_laws ((ofLeftAction k A M h).functor.obj a)
    (fun m β => (middleAssocIso a m β).symm) h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  { μᵣ := fun m β => (middleAssocIso a m β).hom
    δᵣ := fun m β => (middleAssocIso a m β).inv
    δᵣ_naturality_right := h₁.1
    δᵣ_naturality_left := h₁.2.1
    δᵣ_associativity := h₁.2.2.1
    δᵣ_unitality_inv := h₂.1
    μᵣ_naturality_right := h₂.2.1
    μᵣ_naturality_left := h₂.2.2.1
    μᵣ_associativity := h₂.2.2.2.1
    μᵣ_unitality := h₂.2.2.2.2
    μᵣ_comp_δᵣ := fun _ _ => Iso.hom_inv_id _
    δᵣ_comp_μᵣ := fun _ _ => Iso.inv_hom_id _ }

/-- The left action functor `A × M → M` of an `A`–`B`-bimodule category `M` is a balanced
functor of bimodule categories, where `A` is the regular bimodule category over itself. -/
theorem isBimoduleBalanced_ofLeftAction : (ofLeftAction k A M h).IsBimoduleBalanced A B := by
  refine ⟨fun a a' {m m'} g => ?_, fun {a a'} f m β => ?_, fun a a' m β => ?_,
    fun a a₁ a₂ m => ?_, fun a a' m β => ?_⟩
  · change (a ⊗ a') ⊴ₗ g ≫ (αₗ a a' m').hom = (αₗ a a' m).hom ≫ a ⊴ₗ a' ⊴ₗ g
    simp
  · change f ⊵ₗ (m ⊙ᵣ β) ≫ (middleAssocIso a' m β).inv =
      (middleAssocIso a m β).inv ≫ (f ⊵ₗ m) ⊵ᵣ β
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa using (middleAssocIso_hom_naturality f (𝟙 m) (𝟙 β)).symm
  · change (αₗ a a' (m ⊙ᵣ β)).hom ≫ a ⊴ₗ (middleAssocIso a' m β).inv =
      (middleAssocIso (a ⊗ a') m β).inv ≫ (αₗ a a' m).hom ⊵ᵣ β ≫
        (middleAssocIso a (a' ⊙ₗ m) β).hom
    rw [Iso.eq_inv_comp, ← Category.assoc, ← pentagon_left]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  · change (αₗ (a ⊗ a₁) a₂ m).hom ≫ (αₗ a a₁ (a₂ ⊙ₗ m)).hom =
      (α_ a a₁ a₂).hom ⊵ₗ m ≫ (αₗ a (a₁ ⊗ a₂) m).hom ≫ a ⊴ₗ (αₗ a₁ a₂ m).hom
    rw [MonoidalLeftAction.associator_actionHom]
  · change (αₗ a a' (m ⊙ᵣ β)).hom ≫ a ⊴ₗ (middleAssocIso a' m β).inv ≫
        (middleAssocIso a (a' ⊙ₗ m) β).inv =
      (middleAssocIso (a ⊗ a') m β).inv ≫ (αₗ a a' m).hom ⊵ᵣ β
    rw [Iso.eq_inv_comp, ← Category.assoc, ← pentagon_left]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

/-- The bimodule structure of the left action functor `A × M → M` of an `A`–`B`-bimodule
category `M`: the associator of the action and the inverse of the middle associator. -/
def ofLeftAction.bimoduleStructure : (ofLeftAction k A M h).BimoduleStructure A B :=
  ⟨(ofLeftAction.leftLinear k A M h, ofLeftAction.rightLinear k A B M h),
    isBimoduleBalanced_ofLeftAction k A B M h⟩

end LeftAction

section RightAction

variable [Preadditive B] [Linear k B]
  (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))

omit [Preadditive B] [Linear k B] [Preadditive M] [Linear k M] in
/-- The middle associator `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)` of a bimodule category is natural
in `a` and in `m`, and it is compatible with the associator and the unitor of the left
action. -/
theorem ofRightAction.leftLinear_aux (β : B) :
    (∀ {a a' : A} (f : a ⟶ a') (m : M),
        (f ⊵ₗ m) ⊵ᵣ β ≫ (middleAssocIso a' m β).hom =
          (middleAssocIso a m β).hom ≫ f ⊵ₗ (m ⊙ᵣ β)) ∧
      (∀ (a : A) {m m' : M} (g : m ⟶ m'),
        (a ⊴ₗ g) ⊵ᵣ β ≫ (middleAssocIso a m' β).hom =
          (middleAssocIso a m β).hom ≫ a ⊴ₗ (g ⊵ᵣ β)) ∧
      (∀ (a a' : A) (m : M),
        (middleAssocIso (a ⊗ a') m β).hom ≫ (αₗ a a' (m ⊙ᵣ β)).hom =
          (αₗ a a' m).hom ⊵ᵣ β ≫ (middleAssocIso a (a' ⊙ₗ m) β).hom ≫
            a ⊴ₗ (middleAssocIso a' m β).hom) ∧
      ∀ m : M, (middleAssocIso (𝟙_ A) m β).hom ≫ (λₗ (m ⊙ᵣ β)).hom = (λₗ m).hom ⊵ᵣ β := by
  refine ⟨fun {a a'} f m => ?_, fun a {m m'} g => ?_, fun a a' m => ?_, fun m => ?_⟩
  · simpa using middleAssocIso_hom_naturality f (𝟙 m) (𝟙 β)
  · simpa using middleAssocIso_hom_naturality (𝟙 a) g (𝟙 β)
  · rw [pentagon_left]
  · rw [triangle_left]

/-- For an object `b` of `B`, the functor `m ↦ m ⊙ᵣ b` on an `A`–`B`-bimodule category `M`
is left `A`-linear: its lineator `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)` is the middle
associator. -/
instance ofRightAction.leftLinear (β : B) :
    Functor.LeftLinear ((ofRightAction k B M h).functor.flip.obj β) A :=
  have h₁ := ofRightAction.leftLinear_aux A B M β
  have h₂ := leftLineator_inv_laws ((ofRightAction k B M h).functor.flip.obj β)
    (fun a m => middleAssocIso a m β) h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  { μₗ := fun a m => (middleAssocIso a m β).inv
    δₗ := fun a m => (middleAssocIso a m β).hom
    δₗ_naturality_left := h₁.1
    δₗ_naturality_right := h₁.2.1
    δₗ_associativity := h₁.2.2.1
    δₗ_unitality_inv := h₂.1
    μₗ_naturality_left := h₂.2.1
    μₗ_naturality_right := h₂.2.2.1
    μₗ_associativity := h₂.2.2.2.1
    μₗ_unitality := h₂.2.2.2.2
    μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ }

omit [Preadditive B] [Linear k B] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [BimoduleCategory A B M] in
/-- The associator `m ⊙ᵣ (b ⊗ b') ≅ (m ⊙ᵣ b) ⊙ᵣ b'` of a right action is natural in `b'` and
in `b`, and it is compatible with the associator of `B` and with the unitors. -/
theorem ofRightAction.rightLinear_aux (m : M) :
    (∀ (β : B) {β₁ β₂ : B} (f : β₁ ⟶ β₂),
        m ⊴ᵣ (β ◁ f) ≫ (αᵣ m β β₂).hom = (αᵣ m β β₁).hom ≫ (m ⊙ᵣ β) ⊴ᵣ f) ∧
      (∀ {β₁ β₂ : B} (f : β₁ ⟶ β₂) (β' : B),
        m ⊴ᵣ (f ▷ β') ≫ (αᵣ m β₂ β').hom = (αᵣ m β₁ β').hom ≫ (m ⊴ᵣ f) ⊵ᵣ β') ∧
      (∀ β c c' : B, (αᵣ m β (c ⊗ c')).hom ≫ (αᵣ (m ⊙ᵣ β) c c').hom =
        m ⊴ᵣ (α_ β c c').inv ≫ (αᵣ m (β ⊗ c) c').hom ≫ (αᵣ m β c).hom ⊵ᵣ c') ∧
      ∀ β : B, (αᵣ m β (𝟙_ B)).hom ≫ (ρᵣ (m ⊙ᵣ β)).hom = m ⊴ᵣ (ρ_ β).hom := by
  refine ⟨fun β {β₁ β₂} f => by simp, fun {β₁ β₂} f β' => by simp, fun β c c' => ?_,
    fun β => ?_⟩
  · rw [← MonoidalRightAction.actionHom_associator, ← Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
  · rw [MonoidalRightAction.actionHom_rightUnitor]

/-- For an object `m` of a category `M` on which `B` acts from the right, the functor
`b ↦ m ⊙ᵣ b` from `B` to `M` is right `B`-linear: its lineator
`m ⊙ᵣ (b ⊗ b') ≅ (m ⊙ᵣ b) ⊙ᵣ b'` is the associator of the action. -/
instance ofRightAction.rightLinear (m : M) :
    Functor.RightLinear ((ofRightAction k B M h).functor.obj m) B :=
  have h₁ := ofRightAction.rightLinear_aux B M m
  have h₂ := rightLineator_inv_laws ((ofRightAction k B M h).functor.obj m)
    (fun β β' => αᵣ m β β') h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  { μᵣ := fun β β' => (αᵣ m β β').inv
    δᵣ := fun β β' => (αᵣ m β β').hom
    δᵣ_naturality_right := h₁.1
    δᵣ_naturality_left := h₁.2.1
    δᵣ_associativity := h₁.2.2.1
    δᵣ_unitality_inv := h₂.1
    μᵣ_naturality_right := h₂.2.1
    μᵣ_naturality_left := h₂.2.2.1
    μᵣ_associativity := h₂.2.2.2.1
    μᵣ_unitality := h₂.2.2.2.2
    μᵣ_comp_δᵣ := fun _ _ => Iso.inv_hom_id _
    δᵣ_comp_μᵣ := fun _ _ => Iso.hom_inv_id _ }

/-- The right action functor `M × B → M` of an `A`–`B`-bimodule category `M` is a balanced
functor of bimodule categories, where `B` is the regular bimodule category over itself. -/
theorem isBimoduleBalanced_ofRightAction :
    (ofRightAction k B M h).IsBimoduleBalanced A B := by
  refine ⟨fun a m {β β'} g => ?_, fun {m m'} f β c => ?_, fun a m β c => ?_,
    fun a m β β' => ?_, fun m β n c => ?_⟩
  · change (a ⊙ₗ m) ⊴ᵣ g ≫ (middleAssocIso a m β').hom =
      (middleAssocIso a m β).hom ≫ a ⊴ₗ (m ⊴ᵣ g)
    simpa using middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) g
  · change f ⊵ᵣ (β ⊗ c) ≫ (αᵣ m' β c).hom = (αᵣ m β c).hom ≫ (f ⊵ᵣ β) ⊵ᵣ c
    simp
  · change (middleAssocIso a m (β ⊗ c)).hom ≫ a ⊴ₗ (αᵣ m β c).hom =
      (αᵣ (a ⊙ₗ m) β c).hom ≫ (middleAssocIso a m β).hom ⊵ᵣ c ≫
        (middleAssocIso a (m ⊙ᵣ β) c).hom
    rw [pentagon_right]
  · change (αᵣ (a ⊙ₗ m) β β').inv ≫ (middleAssocIso a m (β ⊗ β')).hom =
      (middleAssocIso a m β).hom ⊵ᵣ β' ≫ (middleAssocIso a (m ⊙ᵣ β) β').hom ≫
        a ⊴ₗ (αᵣ m β β').inv
    rw [Iso.inv_comp_eq, ← cancel_mono (a ⊴ₗ (αᵣ m β β').hom)]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact pentagon_right a m β β'
  · change (αᵣ m β (n ⊗ c)).inv ≫ m ⊴ᵣ (α_ β n c).inv ≫ (αᵣ m (β ⊗ n) c).hom =
      (αᵣ (m ⊙ᵣ β) n c).hom ≫ (αᵣ m β n).inv ⊵ᵣ c
    have h₁ := MonoidalRightAction.actionHom_associator β n c m
    rw [Iso.inv_comp_eq, ← cancel_mono ((αᵣ m β n).hom ⊵ᵣ c)]
    simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    rw [← h₁, ← Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]

/-- The bimodule structure of the right action functor `M × B → M` of an `A`–`B`-bimodule
category `M`: the middle associator and the associator of the action. -/
def ofRightAction.bimoduleStructure : (ofRightAction k B M h).BimoduleStructure A B :=
  ⟨(ofRightAction.leftLinear k A B M h, ofRightAction.rightLinear k B M h),
    isBimoduleBalanced_ofRightAction k A B M h⟩

end RightAction

end BalancedFunctor

end

end TensorCat
