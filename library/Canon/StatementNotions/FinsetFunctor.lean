/-
Functors on finite sets given by maps that forget one element.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Card
import Mathlib.Order.Category.Preord

/-!
# Functors on finite sets given by maps that forget one element

Let `V Q` be objects of a category indexed by the finite sets `Q` of elements of `β`, with maps that
forget one element.  If the order in which two elements are forgotten does not matter, then these
maps extend to a functor on the finite sets and the inclusions of subsets.

## Main definitions

* `PLBlob.FinsetFunctor.functor V δ hδ`: the functor.
-/

open CategoryTheory Opposite

noncomputable section

namespace PLBlob.FinsetFunctor

universe u v w

variable {β : Type u} {𝒞 : Type v} [Category.{w} 𝒞] (V : Finset β → 𝒞)
  (δ : ∀ ⦃P Q : Finset β⦄ ⦃a : β⦄, a ∉ P → (∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) → (V Q ⟶ V P))

open Classical in
/-- The map that forgets the elements of `Q` outside `P` one after another. -/
def forget (Q P : Finset β) (h : P ⊆ Q) : V Q ⟶ V P :=
  if h' : ∃ a, a ∈ Q ∧ a ∉ P then
    δ (P := Q.erase h'.choose) (Finset.notMem_erase _ _) (fun b => by
        rw [Finset.mem_erase]
        have := h'.choose_spec.1
        grind) ≫
      forget (Q.erase h'.choose) P (Finset.subset_erase.2 ⟨h, h'.choose_spec.2⟩)
  else eqToHom (congrArg V (h.antisymm' fun a ha => by_contra fun ha' => h' ⟨a, ha, ha'⟩))
termination_by Q.card
decreasing_by exact Finset.card_erase_lt_of_mem h'.choose_spec.1

theorem forget_self (Q : Finset β) : forget V δ Q Q subset_rfl = 𝟙 (V Q) := by
  rw [forget, dif_neg fun ⟨_, h, h'⟩ => h' h]
  rfl

variable {V δ} (hδ : ∀ ⦃P₁ P₂ Q R : Finset β⦄ ⦃a b : β⦄ (ha₁ : a ∉ P₁) (h₁) (hb : b ∉ R) (k₁)
  (hb₂ : b ∉ P₂) (h₂) (ha : a ∉ R) (k₂), (δ ha₁ h₁ : V Q ⟶ V P₁) ≫ (δ hb k₁ : V P₁ ⟶ V R) =
    (δ hb₂ h₂ : V Q ⟶ V P₂) ≫ δ ha k₂)
include hδ

theorem forget_eq : ∀ {Q P : Finset β} (h : P ⊆ Q) {P₁ : Finset β} {a : β} (ha₁ : a ∉ P₁)
    (h₁ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P₁) (hP : P ⊆ P₁),
    forget V δ Q P h = δ ha₁ h₁ ≫ forget V δ P₁ P hP := by
  classical
  have hlt : ∀ {Q P₂ : Finset β} {c : β}, c ∉ P₂ → (∀ b, b ∈ Q ↔ b = c ∨ b ∈ P₂) → P₂ ⊂ Q :=
    fun {_ _ c} hc h => ⟨fun b hb => (h b).2 (.inr hb), fun h' => hc (h' ((h c).2 (.inl rfl)))⟩
  intro Q
  induction Q using Finset.strongInduction with
  | H Q ih =>
    intro P h P₁ a ha₁ h₁ hP
    have h' : ∃ a, a ∈ Q ∧ a ∉ P := ⟨a, (h₁ a).2 (.inl rfl), fun h => ha₁ (hP h)⟩
    have key : ∀ {c : β} {P₂ : Finset β} (hcP : c ∉ P) (hc : c ∉ P₂)
        (h₂ : ∀ b, b ∈ Q ↔ b = c ∨ b ∈ P₂) (hP₂ : P ⊆ P₂),
        δ hc h₂ ≫ forget V δ P₂ P hP₂ = δ ha₁ h₁ ≫ forget V δ P₁ P hP := by
      intro c P₂ hcP hc h₂ hP₂
      obtain rfl | hca := eq_or_ne c a
      · obtain rfl : P₁ = P₂ := Finset.ext fun b => by grind
        rfl
      · have ha : a ∉ P₁.erase c := fun h => ha₁ (Finset.mem_of_mem_erase h)
        have hPR : P ⊆ P₁.erase c := Finset.subset_erase.2 ⟨hP, hcP⟩
        rw [ih P₂ (hlt hc h₂) hP₂ ha (fun b => by grind) hPR,
          ih P₁ (hlt ha₁ h₁) hP (Finset.notMem_erase c P₁) (fun b => by grind) hPR,
          ← Category.assoc, hδ, Category.assoc]
    rw [forget, dif_pos h']
    exact key h'.choose_spec.2 _ _ _

theorem forget_forget : ∀ {Q P R : Finset β} (h : P ⊆ Q) (h' : R ⊆ P),
    forget V δ Q P h ≫ forget V δ P R h' = forget V δ Q R (h'.trans h) := by
  classical
  intro Q
  induction Q using Finset.strongInduction with
  | H Q ih =>
    intro P R h h'
    obtain rfl | hPQ := h.eq_or_ssubset
    · rw [forget_self, Category.id_comp]
    · obtain ⟨a, ha, haP⟩ := Finset.exists_of_ssubset hPQ
      have h₁ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ Q.erase a := fun b => by grind
      have hP := Finset.subset_erase.2 ⟨h, haP⟩
      rw [forget_eq hδ h (Finset.notMem_erase a Q) h₁ hP, Category.assoc,
        ih _ (Finset.erase_ssubset ha), forget_eq hδ _ (Finset.notMem_erase a Q) h₁ (h'.trans hP)]

/-- The functor with values `V Q` and the given maps that forget one element. -/
def functor : (Finset β)ᵒᵖ ⥤ 𝒞 where
  obj Q := V Q.unop
  map {Q P} f := forget V δ Q.unop P.unop (leOfHom f.unop)
  map_id Q := forget_self V δ Q.unop
  map_comp _ _ := (forget_forget hδ _ _).symm

/-- The map of the functor that forgets one element. -/
theorem functor_map {P Q : Finset β} {a : β} (ha : a ∉ P) (h : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
    (f : op Q ⟶ op P) : (functor hδ).map f = δ ha h :=
  (forget_eq hδ (leOfHom f.unop) ha h subset_rfl).trans (by rw [forget_self, Category.comp_id])

end PLBlob.FinsetFunctor

end
