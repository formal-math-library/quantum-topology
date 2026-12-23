/-
Tests for horizontal composites of centered bimodule categories and for the functors induced
on them.
-/
import Canon.PrTensor.HComposite
import Canon.Lemmas.PrTensor.ActionTransport
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CenterActionLineator
import Canon.Lemmas.PrTensor.CenteredZero
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.InducedBalancing
import Canon.Lemmas.PrTensor.InducedPasting
import Canon.Lemmas.PrTensor.IsoSquare
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Lemmas.PrTensor.TwistedUnit
import Canon.Lemmas.PrTensor.UncurryMonoidal
import Canon.Lemmas.PrTensor.ZeroCentered

namespace PrTensor.ProductAction

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [MonoidalCategory C₂] {CC : Type u₃} [Category.{v₃} CC] [MonoidalCategory CC]
  {M : Type u₄} [Category.{v₄} M] {N : Type u₅} [Category.{v₅} N] {Q : Type u₆} [Category.{v₆} Q]

/-- The value of a functor of two variables on a morphism in each. -/
def bimap (F : M ⥤ N ⥤ Q) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (F.obj m).obj n ⟶ (F.obj m').obj n' :=
  (F.map f).app n ≫ (F.obj m').map g

/-- A functor of two variables preserves composition in both. -/
theorem bimap_comp (F : M ⥤ N ⥤ Q) {m m' m'' : M} {n n' n'' : N} (f : m ⟶ m') (g : n ⟶ n')
    (f' : m' ⟶ m'') (g' : n' ⟶ n'') :
    bimap F f g ≫ bimap F f' g' = bimap F (f ≫ f') (g ≫ g') := by
  simp [bimap]

/-- A functor of two variables on a composite of three morphisms in the first. -/
theorem map_comp_app (F : M ⥤ N ⥤ Q) {m₁ m₂ m₃ m₄ : M} (x : m₁ ⟶ m₂) (y : m₂ ⟶ m₃) (z : m₃ ⟶ m₄)
    (n : N) : (F.map (x ≫ y)).app n ≫ (F.map z).app n = (F.map (x ≫ y ≫ z)).app n := by
  simp

/-- Two equations with a common middle part `t`, combined. -/
theorem move_eq {X₁ X₂ X₃ X₄ X₅ X₆ Y₁ Y₂ Y₃ Y₄ : Q} {L₁ : X₁ ≅ Y₁} {L₂ : X₅ ≅ Y₂} {L₃ : X₂ ≅ Y₃}
    {L₄ : X₆ ≅ Y₄} {q : Y₁ ⟶ Y₂} {r : Y₃ ⟶ Y₄} {x : X₁ ⟶ X₂} {y : X₂ ⟶ X₃} {xy : X₁ ⟶ X₃}
    {t : X₃ ⟶ X₄} {z : X₄ ⟶ X₅} {w : X₅ ⟶ X₆} {zw : X₄ ⟶ X₆}
    (h₁ : L₁.hom ≫ q = xy ≫ t ≫ z ≫ L₂.hom) (h₂ : L₃.hom ≫ r = y ≫ t ≫ zw ≫ L₄.hom)
    (hx : x ≫ y = xy) (hz : z ≫ w = zw) :
    L₁.inv ≫ x ≫ L₃.hom ≫ r = q ≫ L₂.inv ≫ w ≫ L₄.hom := by
  rw [h₂, Iso.inv_comp_eq, reassoc_of% h₁, ← hx, ← hz]
  simp

section Left

variable [MonoidalLeftAction C₁ M] [MonoidalLeftAction C₂ N] [MonoidalLeftAction CC Q]
  (G : C₁ ⥤ C₂ ⥤ CC) [(Functor.uncurry.obj G).Monoidal] (F : M ⥤ N ⥤ Q)
  (L : ∀ c₁ c₂ m n, (F.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ n) ≅ (G.obj c₁).obj c₂ ⊙ₗ (F.obj m).obj n)

/-- If the comparison isomorphisms `L` of a functor of two variables are natural and compatible with
the associators, two associative actions multiply to an associative action. -/
theorem assoc_of_assoc
    (hL : ∀ {c₁ c₁' c₂ c₂' m m' n n'} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (g : m ⟶ m') (h : n ⟶ n'),
      bimap F (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h) ≫ (L c₁' c₂' m' n').hom =
        (L c₁ c₂ m n).hom ≫ (bimap G f₁ f₂ ⊙ₗₘ bimap F g h))
    {c₁ : C₁} {c₂ : C₂} {m : M} {n : N}
    (ha : bimap F (αₗ c₁ c₁ m).hom (αₗ c₂ c₂ n).hom ≫ (L c₁ c₂ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
        ((G.obj c₁).obj c₂ ⊴ₗ (L c₁ c₂ m n).hom) =
      (L (c₁ ⊗ c₁) (c₂ ⊗ c₂) m n).hom ≫
        (δ (Functor.uncurry.obj G) (c₁, c₂) (c₁, c₂) ⊵ₗ (F.obj m).obj n) ≫
          (αₗ ((G.obj c₁).obj c₂) ((G.obj c₁).obj c₂) ((F.obj m).obj n)).hom)
    {p₁ : c₁ ⊗ c₁ ⟶ c₁} {p₂ : c₂ ⊗ c₂ ⟶ c₂} {a₁ : c₁ ⊙ₗ m ⟶ m} {a₂ : c₂ ⊙ₗ n ⟶ n}
    (h₁ : (p₁ ⊵ₗ m) ≫ a₁ = (αₗ c₁ c₁ m).hom ≫ (c₁ ⊴ₗ a₁) ≫ a₁)
    (h₂ : (p₂ ⊵ₗ n) ≫ a₂ = (αₗ c₂ c₂ n).hom ≫ (c₂ ⊴ₗ a₂) ≫ a₂) :
    ((μ (Functor.uncurry.obj G) (c₁, c₂) (c₁, c₂) ≫ bimap G p₁ p₂) ⊵ₗ (F.obj m).obj n) ≫
        (L c₁ c₂ m n).inv ≫ bimap F a₁ a₂ =
      (αₗ ((G.obj c₁).obj c₂) ((G.obj c₁).obj c₂) ((F.obj m).obj n)).hom ≫
        ((G.obj c₁).obj c₂ ⊴ₗ ((L c₁ c₂ m n).inv ≫ bimap F a₁ a₂)) ≫
          (L c₁ c₂ m n).inv ≫ bimap F a₁ a₂ := by
  have k₁ : (bimap G p₁ p₂ ⊵ₗ (F.obj m).obj n) ≫ (L c₁ c₂ m n).inv =
      (L (c₁ ⊗ c₁) (c₂ ⊗ c₂) m n).inv ≫ bimap F (p₁ ⊵ₗ m) (p₂ ⊵ₗ n) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hL p₁ p₂ (𝟙 m) (𝟙 n)).symm
  have k₂ : ((G.obj c₁).obj c₂ ⊴ₗ bimap F a₁ a₂) ≫ (L c₁ c₂ m n).inv =
      (L c₁ c₂ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).inv ≫ bimap F (c₁ ⊴ₗ a₁) (c₂ ⊴ₗ a₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hL (𝟙 c₁) (𝟙 c₂) a₁ a₂).symm
  have k₃ : (μ (Functor.uncurry.obj G) (c₁, c₂) (c₁, c₂) ⊵ₗ (F.obj m).obj n) ≫
      (L (c₁ ⊗ c₁) (c₂ ⊗ c₂) m n).inv ≫ bimap F (αₗ c₁ c₁ m).hom (αₗ c₂ c₂ n).hom =
      (αₗ ((G.obj c₁).obj c₂) ((G.obj c₁).obj c₂) ((F.obj m).obj n)).hom ≫
        ((G.obj c₁).obj c₂ ⊴ₗ (L c₁ c₂ m n).inv) ≫ (L c₁ c₂ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).inv := by
    rw [← cancel_mono ((L c₁ c₂ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
      ((G.obj c₁).obj c₂ ⊴ₗ (L c₁ c₂ m n).hom))]
    simp only [Category.assoc, ha, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom,
      Category.comp_id]
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ,
      MonoidalLeftAction.id_actionHomLeft]
    exact Category.id_comp _
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [reassoc_of% k₁, reassoc_of% k₂, bimap_comp, bimap_comp, h₁, h₂, ← bimap_comp,
    reassoc_of% k₃]

/-- If the comparison isomorphisms `L` are natural and compatible with the unitors, two unital actions
multiply to a unital action. -/
theorem unit_of_unit
    (hL : ∀ {c₁ c₁' c₂ c₂' m m' n n'} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (g : m ⟶ m') (h : n ⟶ n'),
      bimap F (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h) ≫ (L c₁' c₂' m' n').hom =
        (L c₁ c₂ m n).hom ≫ (bimap G f₁ f₂ ⊙ₗₘ bimap F g h))
    {c₁ : C₁} {c₂ : C₂} {m : M} {n : N}
    (hu : (L (𝟙_ C₁) (𝟙_ C₂) m n).hom ≫ (η (Functor.uncurry.obj G) ⊵ₗ (F.obj m).obj n) ≫
      (λₗ ((F.obj m).obj n)).hom = bimap F (λₗ m).hom (λₗ n).hom)
    {e₁ : 𝟙_ C₁ ⟶ c₁} {e₂ : 𝟙_ C₂ ⟶ c₂} {a₁ : c₁ ⊙ₗ m ⟶ m} {a₂ : c₂ ⊙ₗ n ⟶ n}
    (h₁ : (e₁ ⊵ₗ m) ≫ a₁ = (λₗ m).hom) (h₂ : (e₂ ⊵ₗ n) ≫ a₂ = (λₗ n).hom) :
    ((ε (Functor.uncurry.obj G) ≫ bimap G e₁ e₂) ⊵ₗ (F.obj m).obj n) ≫
        (L c₁ c₂ m n).inv ≫ bimap F a₁ a₂ = (λₗ ((F.obj m).obj n)).hom := by
  have k₁ : (bimap G e₁ e₂ ⊵ₗ (F.obj m).obj n) ≫ (L c₁ c₂ m n).inv =
      (L (𝟙_ C₁) (𝟙_ C₂) m n).inv ≫ bimap F (e₁ ⊵ₗ m) (e₂ ⊵ₗ n) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hL e₁ e₂ (𝟙 m) (𝟙 n)).symm
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, reassoc_of% k₁, bimap_comp, h₁, h₂,
    ← hu, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    Functor.Monoidal.ε_η, MonoidalLeftAction.id_actionHomLeft]
  exact Category.id_comp _

end Left

section Right

variable [MonoidalRightAction C₁ M] [MonoidalRightAction C₂ N] [MonoidalRightAction CC Q]
  (G : C₁ ⥤ C₂ ⥤ CC) [(Functor.uncurry.obj G).Monoidal] (F : M ⥤ N ⥤ Q)
  (R : ∀ m n d₁ d₂, (F.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ d₂) ≅ (F.obj m).obj n ⊙ᵣ (G.obj d₁).obj d₂)

/-- Associative right actions multiply to an associative right action. -/
theorem right_assoc_of_assoc
    (hR : ∀ {m m' n n' d₁ d₁' d₂ d₂'} (g : m ⟶ m') (h : n ⟶ n') (f₁ : d₁ ⟶ d₁') (f₂ : d₂ ⟶ d₂'),
      bimap F (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂) ≫ (R m' n' d₁' d₂').hom =
        (R m n d₁ d₂).hom ≫ (bimap F g h ⊙ᵣₘ bimap G f₁ f₂))
    {d₁ : C₁} {d₂ : C₂} {m : M} {n : N}
    (ha : bimap F (αᵣ m d₁ d₁).hom (αᵣ n d₂ d₂).hom ≫ (R (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁ d₂).hom ≫
        ((R m n d₁ d₂).hom ⊵ᵣ (G.obj d₁).obj d₂) =
      (R m n (d₁ ⊗ d₁) (d₂ ⊗ d₂)).hom ≫
        ((F.obj m).obj n ⊴ᵣ δ (Functor.uncurry.obj G) (d₁, d₂) (d₁, d₂)) ≫
          (αᵣ ((F.obj m).obj n) ((G.obj d₁).obj d₂) ((G.obj d₁).obj d₂)).hom)
    {p₁ : d₁ ⊗ d₁ ⟶ d₁} {p₂ : d₂ ⊗ d₂ ⟶ d₂} {b₁ : m ⊙ᵣ d₁ ⟶ m} {b₂ : n ⊙ᵣ d₂ ⟶ n}
    (h₁ : (m ⊴ᵣ p₁) ≫ b₁ = (αᵣ m d₁ d₁).hom ≫ (b₁ ⊵ᵣ d₁) ≫ b₁)
    (h₂ : (n ⊴ᵣ p₂) ≫ b₂ = (αᵣ n d₂ d₂).hom ≫ (b₂ ⊵ᵣ d₂) ≫ b₂) :
    ((F.obj m).obj n ⊴ᵣ (μ (Functor.uncurry.obj G) (d₁, d₂) (d₁, d₂) ≫ bimap G p₁ p₂)) ≫
        (R m n d₁ d₂).inv ≫ bimap F b₁ b₂ =
      (αᵣ ((F.obj m).obj n) ((G.obj d₁).obj d₂) ((G.obj d₁).obj d₂)).hom ≫
        (((R m n d₁ d₂).inv ≫ bimap F b₁ b₂) ⊵ᵣ (G.obj d₁).obj d₂) ≫
          (R m n d₁ d₂).inv ≫ bimap F b₁ b₂ := by
  have k₁ : ((F.obj m).obj n ⊴ᵣ bimap G p₁ p₂) ≫ (R m n d₁ d₂).inv =
      (R m n (d₁ ⊗ d₁) (d₂ ⊗ d₂)).inv ≫ bimap F (m ⊴ᵣ p₁) (n ⊴ᵣ p₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hR (𝟙 m) (𝟙 n) p₁ p₂).symm
  have k₂ : (bimap F b₁ b₂ ⊵ᵣ (G.obj d₁).obj d₂) ≫ (R m n d₁ d₂).inv =
      (R (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁ d₂).inv ≫ bimap F (b₁ ⊵ᵣ d₁) (b₂ ⊵ᵣ d₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hR b₁ b₂ (𝟙 d₁) (𝟙 d₂)).symm
  have k₃ : ((F.obj m).obj n ⊴ᵣ μ (Functor.uncurry.obj G) (d₁, d₂) (d₁, d₂)) ≫
      (R m n (d₁ ⊗ d₁) (d₂ ⊗ d₂)).inv ≫ bimap F (αᵣ m d₁ d₁).hom (αᵣ n d₂ d₂).hom =
      (αᵣ ((F.obj m).obj n) ((G.obj d₁).obj d₂) ((G.obj d₁).obj d₂)).hom ≫
        ((R m n d₁ d₂).inv ⊵ᵣ (G.obj d₁).obj d₂) ≫ (R (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁ d₂).inv := by
    rw [← cancel_mono ((R (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁ d₂).hom ≫
      ((R m n d₁ d₂).hom ⊵ᵣ (G.obj d₁).obj d₂))]
    simp only [Category.assoc, ha, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft,
      Category.comp_id]
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalRightAction.actionHomRight_id]
    exact Category.id_comp _
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
    Category.assoc]
  rw [reassoc_of% k₁, reassoc_of% k₂, bimap_comp, bimap_comp, h₁, h₂, ← bimap_comp,
    reassoc_of% k₃]

/-- Unital right actions multiply to a unital right action. -/
theorem right_unit_of_unit
    (hR : ∀ {m m' n n' d₁ d₁' d₂ d₂'} (g : m ⟶ m') (h : n ⟶ n') (f₁ : d₁ ⟶ d₁') (f₂ : d₂ ⟶ d₂'),
      bimap F (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂) ≫ (R m' n' d₁' d₂').hom =
        (R m n d₁ d₂).hom ≫ (bimap F g h ⊙ᵣₘ bimap G f₁ f₂))
    {d₁ : C₁} {d₂ : C₂} {m : M} {n : N}
    (hu : (R m n (𝟙_ C₁) (𝟙_ C₂)).hom ≫ ((F.obj m).obj n ⊴ᵣ η (Functor.uncurry.obj G)) ≫
      (ρᵣ ((F.obj m).obj n)).hom = bimap F (ρᵣ m).hom (ρᵣ n).hom)
    {e₁ : 𝟙_ C₁ ⟶ d₁} {e₂ : 𝟙_ C₂ ⟶ d₂} {b₁ : m ⊙ᵣ d₁ ⟶ m} {b₂ : n ⊙ᵣ d₂ ⟶ n}
    (h₁ : (m ⊴ᵣ e₁) ≫ b₁ = (ρᵣ m).hom) (h₂ : (n ⊴ᵣ e₂) ≫ b₂ = (ρᵣ n).hom) :
    ((F.obj m).obj n ⊴ᵣ (ε (Functor.uncurry.obj G) ≫ bimap G e₁ e₂)) ≫
        (R m n d₁ d₂).inv ≫ bimap F b₁ b₂ = (ρᵣ ((F.obj m).obj n)).hom := by
  have k₁ : ((F.obj m).obj n ⊴ᵣ bimap G e₁ e₂) ≫ (R m n d₁ d₂).inv =
      (R m n (𝟙_ C₁) (𝟙_ C₂)).inv ≫ bimap F (m ⊴ᵣ e₁) (n ⊴ᵣ e₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hR (𝟙 m) (𝟙 n) e₁ e₂).symm
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, reassoc_of% k₁, bimap_comp, h₁, h₂,
    ← hu, Iso.inv_hom_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
    Functor.Monoidal.ε_η, MonoidalRightAction.actionHomRight_id]
  exact Category.id_comp _

end Right

section Middle

variable {D₁ : Type u₇} [Category.{v₇} D₁] [MonoidalCategory D₁] {D₂ : Type u₈} [Category.{v₈} D₂]
  [MonoidalCategory D₂] {DD : Type u₉} [Category.{v₉} DD] [MonoidalCategory DD]
  [MonoidalLeftAction C₁ M] [MonoidalLeftAction C₂ N] [MonoidalLeftAction CC Q]
  [MonoidalRightAction D₁ M] [MonoidalRightAction D₂ N] [MonoidalRightAction DD Q]
  (G : C₁ ⥤ C₂ ⥤ CC) (H : D₁ ⥤ D₂ ⥤ DD) (F : M ⥤ N ⥤ Q)
  (L : ∀ c₁ c₂ m n, (F.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ n) ≅ (G.obj c₁).obj c₂ ⊙ₗ (F.obj m).obj n)
  (R : ∀ m n d₁ d₂, (F.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ d₂) ≅ (F.obj m).obj n ⊙ᵣ (H.obj d₁).obj d₂)

/-- Left and right actions that commute multiply to actions that commute. -/
theorem commute_of_middle
    (hL : ∀ {c₁ c₁' c₂ c₂' m m' n n'} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (g : m ⟶ m') (h : n ⟶ n'),
      bimap F (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h) ≫ (L c₁' c₂' m' n').hom =
        (L c₁ c₂ m n).hom ≫ (bimap G f₁ f₂ ⊙ₗₘ bimap F g h))
    (hR : ∀ {m m' n n' d₁ d₁' d₂ d₂'} (g : m ⟶ m') (h : n ⟶ n') (f₁ : d₁ ⟶ d₁') (f₂ : d₂ ⟶ d₂'),
      bimap F (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂) ≫ (R m' n' d₁' d₂').hom =
        (R m n d₁ d₂).hom ≫ (bimap F g h ⊙ᵣₘ bimap H f₁ f₂))
    {c₁ : C₁} {c₂ : C₂} {m : M} {n : N} {d₁ : D₁} {d₂ : D₂}
    {s₁ : (c₁ ⊙ₗ m) ⊙ᵣ d₁ ⟶ c₁ ⊙ₗ (m ⊙ᵣ d₁)} {s₂ : (c₂ ⊙ₗ n) ⊙ᵣ d₂ ⟶ c₂ ⊙ₗ (n ⊙ᵣ d₂)}
    {s : ((G.obj c₁).obj c₂ ⊙ₗ (F.obj m).obj n) ⊙ᵣ (H.obj d₁).obj d₂ ⟶
      (G.obj c₁).obj c₂ ⊙ₗ ((F.obj m).obj n ⊙ᵣ (H.obj d₁).obj d₂)}
    (hs : bimap F s₁ s₂ ≫ (L c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
        ((G.obj c₁).obj c₂ ⊴ₗ (R m n d₁ d₂).hom) =
      (R (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).hom ≫ ((L c₁ c₂ m n).hom ⊵ᵣ (H.obj d₁).obj d₂) ≫ s)
    {a₁ : c₁ ⊙ₗ m ⟶ m} {a₂ : c₂ ⊙ₗ n ⟶ n} {b₁ : m ⊙ᵣ d₁ ⟶ m} {b₂ : n ⊙ᵣ d₂ ⟶ n}
    (h₁ : (a₁ ⊵ᵣ d₁) ≫ b₁ = s₁ ≫ (c₁ ⊴ₗ b₁) ≫ a₁) (h₂ : (a₂ ⊵ᵣ d₂) ≫ b₂ = s₂ ≫ (c₂ ⊴ₗ b₂) ≫ a₂) :
    (((L c₁ c₂ m n).inv ≫ bimap F a₁ a₂) ⊵ᵣ (H.obj d₁).obj d₂) ≫
        (R m n d₁ d₂).inv ≫ bimap F b₁ b₂ =
      s ≫ ((G.obj c₁).obj c₂ ⊴ₗ ((R m n d₁ d₂).inv ≫ bimap F b₁ b₂)) ≫
        (L c₁ c₂ m n).inv ≫ bimap F a₁ a₂ := by
  have k₁ : (bimap F a₁ a₂ ⊵ᵣ (H.obj d₁).obj d₂) ≫ (R m n d₁ d₂).inv =
      (R (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).inv ≫ bimap F (a₁ ⊵ᵣ d₁) (a₂ ⊵ᵣ d₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hR a₁ a₂ (𝟙 d₁) (𝟙 d₂)).symm
  have k₂ : ((G.obj c₁).obj c₂ ⊴ₗ bimap F b₁ b₂) ≫ (L c₁ c₂ m n).inv =
      (L c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).inv ≫ bimap F (c₁ ⊴ₗ b₁) (c₂ ⊴ₗ b₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [bimap] using (hL (𝟙 c₁) (𝟙 c₂) b₁ b₂).symm
  have k₃ : ((L c₁ c₂ m n).inv ⊵ᵣ (H.obj d₁).obj d₂) ≫ (R (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).inv ≫
      bimap F s₁ s₂ = s ≫ ((G.obj c₁).obj c₂ ⊴ₗ (R m n d₁ d₂).inv) ≫
        (L c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).inv := by
    rw [← cancel_mono ((L c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
      ((G.obj c₁).obj c₂ ⊴ₗ (R m n d₁ d₂).hom))]
    simp only [Category.assoc, hs, Iso.inv_hom_id_assoc,
      MonoidalRightAction.inv_hom_actionHomLeft_assoc, MonoidalLeftAction.actionHomRight_inv_hom,
      Category.comp_id]
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [reassoc_of% k₁, reassoc_of% k₂, bimap_comp, bimap_comp, h₁, h₂, ← bimap_comp,
    reassoc_of% k₃]

end Middle

end PrTensor.ProductAction

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimod

section HComposite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃}

variable {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD}

/-- The right action of `B` on a centered bimodule category between `A`–`B`-central algebras
`C` and `D` is `m ⊙ᵣ b = m ⊙ᵣ F_D (𝟙 ⊠ b)`. -/
theorem rightAction_actionObj {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) (m : M.carrier) (b : B.carrier) :
    m ⊙ᵣ b = m ⊙ᵣ (D.right.obj b).1 :=
  rfl

/-- The left action of `A` on a centered bimodule category between `A`–`B`-central algebras
`C` and `D` is `a ⊙ₗ n = F_C (a ⊠ 𝟙) ⊙ₗ n`. -/
theorem leftAction_actionObj {A B : BrTensCat k} {C D : CentralAlg A B}
    (N : CenteredBimod C D) (a : A.carrier) (n : N.carrier) :
    a ⊙ₗ n = (C.left.obj a).1 ⊙ₗ n :=
  rfl

/-- The factorization property of a horizontal composite: every balanced functor from
`M × N` to a locally presentable category that is cocontinuous and linear in each variable
is isomorphic, as a balanced functor, to `(m, n) ↦ m ⊠ n` followed by a cocontinuous linear
functor out of the composite. -/
theorem HComposite.exists_factorization (h : HComposite M N cC cD Q) {L : Type (u + 1)}
    [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : TensorCat.BalancedFunctor k A₂.carrier M.carrier N.carrier L)
    (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : Q.carrier ⥤ L) (hG : IsCocontinuousLinear k G),
      Nonempty (h.functor.postcomp G hG.isRightExactLinear ≅ F) :=
  h.isRelativeDeligneKellyProduct.exists_factorization F hF

/-- The objects `m ⊠ n` of a horizontal composite detect natural transformations of
cocontinuous linear functors out of it. -/
theorem HComposite.natTrans_ext (h : HComposite M N cC cD Q) {L : Type (u + 1)}
    [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    {G G' : Q.carrier ⥤ L} (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M.carrier) (n : N.carrier),
      θ.app ((h.functor.functor.obj m).obj n) = θ'.app ((h.functor.functor.obj m).obj n)) :
    θ = θ' :=
  h.isRelativeDeligneKellyProduct.natTrans_ext hG hG' θ θ' hθ

/-- The horizontal composite is unique up to equivalence: two presentations of horizontal
composites of `M` and `N` differ by a cocontinuous linear equivalence of the underlying
categories that carries one functor `(m, n) ↦ m ⊠ n` to the other, compatibly with the
balancings. -/
theorem HComposite.exists_equivalence (h : HComposite M N cC cD Q)
    (h' : HComposite M N cC cD Q') :
    ∃ (e : Q.carrier ≌ Q'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (h.functor.postcomp e.functor he.isRightExactLinear ≅ h'.functor) :=
  h.isRelativeDeligneKellyProduct.exists_equivalence h'.isRelativeDeligneKellyProduct

/-- The identity centered bimodules compose horizontally to the identity centered bimodule
of the composite. -/
noncomputable def HComposite.regular (cC : CentralAlg.Composite C₁ C₂ CC) :
    HComposite (regular C₁) (regular C₂) cC cC (regular CC) where
  functor := cC.balanced
  isRelativeDeligneKellyProduct := cC.isRelativeDeligneKellyProduct
  leftIso c₁ c₂ m n :=
    (Functor.Monoidal.μIso (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (m, n)).symm
  rightIso m n d₁ d₂ :=
    (Functor.Monoidal.μIso (Functor.uncurry.obj cC.balanced.functor) (m, n) (d₁, d₂)).symm
  leftIso_naturality f₁ f₂ g h :=
    (Category.assoc _ _ _).symm.trans
      (δ_natural (Functor.uncurry.obj cC.balanced.functor) (Prod.mkHom f₁ f₂)
        (Prod.mkHom g h)).symm
  rightIso_naturality g h f₁ f₂ :=
    (Category.assoc _ _ _).symm.trans
      (δ_natural (Functor.uncurry.obj cC.balanced.functor) (Prod.mkHom g h)
        (Prod.mkHom f₁ f₂)).symm
  leftIso_associativity c₁ c₁' c₂ c₂' m n :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂)
        (c₁', c₂') (m, n)).symm
  leftIso_unitality m n :=
    Functor.OplaxMonoidal.left_unitality_hom (Functor.uncurry.obj cC.balanced.functor) (m, n)
  rightIso_associativity m n d₁ d₁' d₂ d₂' :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity_inv (Functor.uncurry.obj cC.balanced.functor) (m, n)
        (d₁, d₂) (d₁', d₂')).symm
  rightIso_unitality m n :=
    Functor.OplaxMonoidal.right_unitality_hom (Functor.uncurry.obj cC.balanced.functor) (m, n)
  middle c₁ c₂ m n d₁ d₂ :=
    (Category.assoc _ _ _).symm.trans
      (Functor.OplaxMonoidal.associativity (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂)
        (m, n) (d₁, d₂)).symm
  leftIso_balancing c₁ a c₂ m n :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_left c₁ m a c₂ n)
  balancing_leftIso c₁ c₂ m a n :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_right c₁ m a c₂ n)
  rightIso_balancing m n d₁ a d₂ :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_right m d₁ a n d₂)
  balancing_rightIso m a n d₁ d₂ :=
    PrTensorLemmas.δ_comp_eq_of_comp_μ_eq cC.balanced.functor _ _ _ _
      (cC.balancing_tensor_left m d₁ a n d₂)
  centering_eq p m n :=
    PrTensorLemmas.eq_inv_whiskerRight_comp_of_whiskerRight_comp_eq (cC.centralIso.app p) _ _ _ _ _
      (cC.centralIso_halfBraiding p m n)

/-- Horizontal composites exist: the identity centered bimodule of a central algebra `C` is
the horizontal composite of itself and the identity centered bimodule of a regular central
algebra, over the presentation of `C` as the composite of `C` and the regular central
algebra. -/
theorem nonempty_hcomposite_regular_rightUnit (C : CentralAlg A₁ A₂)
    (R : CentralAlg.Regular A₂) :
    Nonempty (HComposite (regular C) (regular R.toCentralAlg)
      (CentralAlg.Composite.rightUnit C R) (CentralAlg.Composite.rightUnit C R) (regular C)) :=
  ⟨HComposite.regular _⟩

/-- A horizontal composite exists with nothing assumed: over the braided tensor category of
vector spaces with its canonical regular central algebra, the identity centered bimodule of
the vector spaces is the horizontal composite of itself with itself. -/
theorem nonempty_hcomposite_regular_vect (k : Type u) [Field k] :
    Nonempty (HComposite
      (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
      (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
      (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k)))
      (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k)))
      (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)) :=
  nonempty_hcomposite_regular_rightUnit _ _

/-- In the horizontal composite of identity centered bimodules the object `c₁ ⊠ c₂` is that
of the composite of the central algebras. -/
theorem HComposite.regular_functor_obj_obj (cC : CentralAlg.Composite C₁ C₂ CC)
    (c₁ : C₁.carrier) (c₂ : C₂.carrier) :
    ((HComposite.regular cC).functor.functor.obj c₁).obj c₂ =
      (cC.balanced.functor.obj c₁).obj c₂ :=
  rfl

/-- The zero centered bimodule category is not the horizontal composite of the identity
centered bimodules of two central algebras whose composite has a nonzero unit object: the
functor `(c₁, c₂) ↦ c₁ ⊠ c₂` of the composite of the algebras is a cocontinuous balanced
functor that takes the value `𝟙 ⊠ 𝟙 ≅ 𝟙`, so it does not factor through the zero
category. -/
theorem not_nonempty_hcomposite_zero {C₁ : CentralAlg A₁ A₂} {C₂ : CentralAlg A₂ A₃}
    {CC : CentralAlg A₁ A₃} (cC : CentralAlg.Composite C₁ C₂ CC)
    (h0 : ¬ Limits.IsZero (𝟙_ CC.carrier)) :
    ¬ Nonempty (HComposite (regular C₁) (regular C₂) cC cC (CenteredBimod.zero CC CC)) := by
  rintro ⟨h⟩
  have : IsLocallyPresentable.{u} CC.carrier := CC.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_factorization cC.balanced
    cC.isRelativeDeligneKellyProduct.isCocontinuousBilinear
  have := hG.1
  have hz : Limits.IsZero
      (G.obj ((h.functor.functor.obj (𝟙_ C₁.carrier)).obj (𝟙_ C₂.carrier))) :=
    G.map_isZero (CenteredBimod.isZero_zero _ _ _)
  have e1 := ((TensorCat.BalancedFunctor.functorIso e).app (𝟙_ C₁.carrier)).app (𝟙_ C₂.carrier)
  have e2 : 𝟙_ CC.carrier ≅ (cC.balanced.functor.obj (𝟙_ C₁.carrier)).obj (𝟙_ C₂.carrier) :=
    Functor.Monoidal.εIso (Functor.uncurry.obj cC.balanced.functor)
  exact h0 ((hz.of_iso e1.symm).of_iso e2)

/-- A failure with nothing assumed: the zero centered bimodule category is not the horizontal
composite of the identity centered bimodule of the vector spaces with itself. -/
theorem not_nonempty_hcomposite_zero_vect (k : Type u) [Field k] :
    ¬ Nonempty (HComposite
      (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
      (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
      (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k)))
      (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k)))
      (CenteredBimod.zero _ _)) :=
  not_nonempty_hcomposite_zero _ (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k)

/-- The identity functors induce the identity functor on a horizontal composite. -/
theorem isHInducedFunctor_id (c : HComposite M N cC cD Q) :
    IsHInducedFunctor c c (𝟙 M) (𝟙 N) (𝟙 Q) := by
  refine ⟨fun m n => Iso.refl _, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m a n
    change (c.functor.balancing m a n).hom ≫ 𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ (c.functor.balancing m a n).hom
    simp
  · intro c₁ c₂ m n
    change (c.leftIso c₁ c₂ m n).hom ≫ 𝟙 _ ≫ ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ 𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app (c₂ ⊙ₗ n) ≫
        (c.functor.functor.obj (c₁ ⊙ₗ m)).map (𝟙 _) ≫ (c.leftIso c₁ c₂ m n).hom
    simp
  · intro m n d₁ d₂
    change (c.rightIso m n d₁ d₂).hom ≫ 𝟙 _ ≫ (𝟙 _ ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app (n ⊙ᵣ d₂) ≫
        (c.functor.functor.obj (m ⊙ᵣ d₁)).map (𝟙 _) ≫ (c.rightIso m n d₁ d₂).hom
    simp

/-- A centered bimodule functor induced on horizontal composites takes `m ⊠ n` to
`F m ⊠ G n`, up to isomorphism. -/
theorem IsHInducedFunctor.nonempty_obj_iso {M' : CenteredBimod C₁ D₁} {N' : CenteredBimod C₂ D₂}
    {c : HComposite M N cC cD Q} {c' : HComposite M' N' cC cD Q'} {F : M ⟶ M'} {G : N ⟶ N'}
    {H : Q ⟶ Q'} (h : IsHInducedFunctor c c' F G H) (m : M.carrier) (n : N.carrier) :
    Nonempty (H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toHom.toBimoduleFunctor.toFunctor.obj n)) :=
  h.elim fun e _ => ⟨e m n⟩

/-- The zero functor is not induced on horizontal composites by centered bimodule functors
`F` and `G`, unless all the objects `F m ⊠ G n` are zero. -/
theorem not_isHInducedFunctor_zeroCenteredHom {M' : CenteredBimod C₁ D₁}
    {N' : CenteredBimod C₂ D₂} (c : HComposite M N cC cD Q) (c' : HComposite M' N' cC cD Q')
    (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier)
    (h0 : ¬ Limits.IsZero
      ((c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toHom.toBimoduleFunctor.toFunctor.obj n))) :
    ¬ IsHInducedFunctor c c' F G (PrTensorLemmas.zeroCenteredHom Q Q') := fun h =>
  (h.nonempty_obj_iso m n).elim fun e =>
    h0 ((PrTensorLemmas.isZero_zeroCenteredHom_obj Q Q' _).of_iso e.symm)

/-- The zero functor is not induced by the identity functors on the horizontal composite of
the identity centered bimodules of two central algebras whose composite has a nonzero unit
object: the induced functor takes `𝟙 ⊠ 𝟙` to `𝟙 ⊠ 𝟙`, up to isomorphism. -/
theorem not_isHInducedFunctor_zero {C₁ : CentralAlg A₁ A₂} {C₂ : CentralAlg A₂ A₃}
    {CC : CentralAlg A₁ A₃} (cC : CentralAlg.Composite C₁ C₂ CC)
    (h0 : ¬ Limits.IsZero (𝟙_ CC.carrier)) :
    ¬ IsHInducedFunctor (HComposite.regular cC) (HComposite.regular cC) (𝟙 (regular C₁))
      (𝟙 (regular C₂)) (PrTensorLemmas.zeroCenteredHom (regular CC) (regular CC)) :=
  not_isHInducedFunctor_zeroCenteredHom _ _ _ _ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) fun hz =>
    h0 (hz.of_iso (Functor.Monoidal.εIso (Functor.uncurry.obj cC.balanced.functor)))

/-- The zero functor is induced on horizontal composites by the zero functor and any centered
bimodule functor `G`: the objects `0 ⊠ G n` are zero objects, since `m ⊠ n` is additive in
`m`. -/
theorem isHInducedFunctor_zeroCenteredHom {M' : CenteredBimod C₁ D₁} {N' : CenteredBimod C₂ D₂}
    (c : HComposite M N cC cD Q) (c' : HComposite M' N' cC cD Q') (G : N ⟶ N') :
    IsHInducedFunctor c c' (PrTensorLemmas.zeroCenteredHom M M') G
      (PrTensorLemmas.zeroCenteredHom Q Q') := by
  have hz := PrTensorLemmas.isZero_zeroCenteredHom_obj Q Q'
  have hz' : ∀ (m : M.carrier) (n : N.carrier), Limits.IsZero
      ((c'.functor.functor.obj ((PrTensorLemmas.zeroCenteredHom M
        M').toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n)) := fun m n => by
    have := (c'.functor.isRightExactBilinear.2 (G.toHom.toBimoduleFunctor.toFunctor.obj n)).1
    exact (c'.functor.functor.flip.obj (G.toHom.toBimoduleFunctor.toFunctor.obj n)).map_isZero
      (PrTensorLemmas.isZero_zeroCenteredHom_obj M M' m)
  exact ⟨fun m n => (hz _).iso (hz' m n), fun _ _ => (hz _).eq_of_src _ _,
    fun _ _ _ => (hz _).eq_of_src _ _, fun _ _ _ _ => (hz _).eq_of_src _ _,
    fun _ _ _ _ => (hz _).eq_of_src _ _⟩

/-- The morphism `F_CC (p) ⊙ₗ (m ⊠ n) ⟶ (m ⊠ n) ⊙ᵣ F_DD (p)` made of the centered structures
of `M` at `(p.1, 𝟙)` and of `N` at `(𝟙, p.2)`, through the comparison isomorphisms of a
horizontal composite. -/
noncomputable def HComposite.pairedCentering (h : HComposite M N cC cD Q)
    (p : A₁.carrier × A₃.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (CC.functor.obj p).1 ⊙ₗ (h.functor.functor.obj m).obj n ⟶
      (h.functor.functor.obj m).obj n ⊙ᵣ (DD.functor.obj p).1 :=
  (cC.centralIso.inv.app p ⊵ₗ (h.functor.functor.obj m).obj n) ≫
    (h.leftIso (C₁.left.obj p.1).1 (C₂.right.obj p.2).1 m n).inv ≫
      (h.functor.functor.map (M.centering (p.1, 𝟙_ A₂.bop.carrier) m).hom).app
          ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
        (h.functor.functor.obj (m ⊙ᵣ (D₁.left.obj p.1).1)).map
            (N.centering (𝟙_ A₂.carrier, p.2) n).hom ≫
          (h.rightIso m n (D₁.left.obj p.1).1 (D₂.right.obj p.2).1).hom ≫
            ((h.functor.functor.obj m).obj n ⊴ᵣ cD.centralIso.hom.app p)

/-- The centered structure of a horizontal composite is determined by its values on the
objects `m ⊠ n`: a natural transformation from `F_CC (p) ⊙ₗ -` to `- ⊙ᵣ F_DD (p)` that takes
on these objects the values made of the centered structures of `M` and of `N` is the
centered structure of the composite at `p`. -/
theorem HComposite.centering_unique (h : HComposite M N cC cD Q)
    (p : A₁.carrier × A₃.bop.carrier)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (CC.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj (DD.functor.obj p).1)
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      ζ.app ((h.functor.functor.obj m).obj n) = h.pairedCentering p m n)
    (q : Q.carrier) : ζ.app q = (Q.centering p q).hom := by
  have hC : (CC.functor.map (𝟙 p)).f = 𝟙 (CC.functor.obj p).1 :=
    congrArg Center.Hom.f (CC.functor.map_id p)
  have hD : (DD.functor.map (𝟙 p)).f = 𝟙 (DD.functor.obj p).1 :=
    congrArg Center.Hom.f (DD.functor.map_id p)
  let η : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (CC.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj (DD.functor.obj p).1 :=
    { app := fun q => (Q.centering p q).hom
      naturality := fun q q' g => by
        have h1 := Q.centering_naturality (𝟙 p) g
        rw [hC, hD, MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h1
        exact h1 }
  have := Q.toBimodCatB.isLocallyPresentable
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext
    (Q.toBimodCatB.leftAction_bilinear.1 (CC.functor.obj p).1)
    (Q.toBimodCatB.rightAction_bilinear.1 (DD.functor.obj p).1) ζ η
    (fun m n => (hζ m n).trans (h.centering_eq p m n).symm)
  exact congrArg (fun t => t.app q) h2

/-- The middle associator of a horizontal composite is determined by those of `M` and `N`.  A
natural transformation from `((c₁ ⊠ c₂) ⊙ₗ -) ⊙ᵣ (d₁ ⊠ d₂)` to `(c₁ ⊠ c₂) ⊙ₗ (- ⊙ᵣ (d₁ ⊠ d₂))`
that is made at the objects `m ⊠ n` of the middle associators of `M` and of `N`, through the
comparison isomorphisms of the composite, is the middle associator of the composite. -/
theorem HComposite.middleAssoc_unique (h : HComposite M N cC cD Q) (c₁ : C₁.carrier)
    (c₂ : C₂.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj c₁).obj c₂) ⋙
        (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj d₁).obj d₂) ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj d₁).obj d₂) ⋙
        (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj c₁).obj c₂))
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.rightIso (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).hom ≫
          ((h.leftIso c₁ c₂ m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
            ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (TensorCat.BimoduleCategory.middleAssocIso c₁ m d₁).hom).app
            ((c₂ ⊙ₗ n) ⊙ᵣ d₂) ≫
          (h.functor.functor.obj (c₁ ⊙ₗ m ⊙ᵣ d₁)).map
              (TensorCat.BimoduleCategory.middleAssocIso c₂ n d₂).hom ≫
            (h.leftIso c₁ c₂ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
              ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (h.rightIso m n d₁ d₂).hom))
    (q : Q.carrier) :
    ζ.app q = (TensorCat.BimoduleCategory.middleAssocIso ((cC.balanced.functor.obj c₁).obj c₂) q
      ((cD.balanced.functor.obj d₁).obj d₂)).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let X := (cC.balanced.functor.obj c₁).obj c₂
  let Y := (cD.balanced.functor.obj d₁).obj d₂
  let η : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj X ⋙
        (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj Y ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj Y ⋙
        (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj X :=
    { app := fun q => (TensorCat.BimoduleCategory.middleAssocIso X q Y).hom
      naturality := fun q q' g => by
        have h1 := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 X) g (𝟙 Y)
        simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h1
        exact h1 }
  have hL := Q.toBimodCatB.leftAction_bilinear.1 X
  have hR := Q.toBimodCatB.rightAction_bilinear.1 Y
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext (hL.comp k hR) (hR.comp k hL) ζ η
    fun m n => by
      have h3 := (hζ m n).trans (h.middle c₁ c₂ m n d₁ d₂)
      exact (cancel_epi ((h.leftIso c₁ c₂ m n).hom ⊵ᵣ Y)).1
        ((cancel_epi (h.rightIso (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) d₁ d₂).hom).1 h3)
  exact congrArg (fun t => t.app q) h2

/-- The associator of the left action on a horizontal composite is determined by those of `M` and
`N`: a natural transformation from `((c₁ ⊠ c₂) ⊗ (c₁' ⊠ c₂')) ⊙ₗ -` to
`(c₁ ⊠ c₂) ⊙ₗ (c₁' ⊠ c₂') ⊙ₗ -` that is made at the objects `m ⊠ n` of the two associators is that
of the composite. -/
theorem HComposite.leftAssoc_unique (h : HComposite M N cC cD Q) (c₁ c₁' : C₁.carrier)
    (c₂ c₂' : C₂.carrier)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj c₁).obj c₂ ⊗ (cC.balanced.functor.obj c₁').obj c₂') ⟶
        (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
            ((cC.balanced.functor.obj c₁').obj c₂') ⋙
          (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
            ((cC.balanced.functor.obj c₁).obj c₂))
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.leftIso (c₁ ⊗ c₁') (c₂ ⊗ c₂') m n).hom ≫
          (δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (c₁', c₂') ⊵ₗ
            (h.functor.functor.obj m).obj n) ≫ ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (αₗ c₁ c₁' m).hom).app ((c₂ ⊗ c₂') ⊙ₗ n) ≫
          (h.functor.functor.obj (c₁ ⊙ₗ c₁' ⊙ₗ m)).map (αₗ c₂ c₂' n).hom ≫
            (h.leftIso c₁ c₂ (c₁' ⊙ₗ m) (c₂' ⊙ₗ n)).hom ≫
              ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (h.leftIso c₁' c₂' m n).hom))
    (q : Q.carrier) :
    ζ.app q = (αₗ ((cC.balanced.functor.obj c₁).obj c₂) ((cC.balanced.functor.obj c₁').obj c₂')
      q).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let X := (cC.balanced.functor.obj c₁).obj c₂
  let X' := (cC.balanced.functor.obj c₁').obj c₂'
  let η : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (X ⊗ X') ⟶
      (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj X' ⋙
        (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj X :=
    { app := fun q => (αₗ X X' q).hom
      naturality := fun q q' g => by
        have h1 := MonoidalLeftAction.actionAssocIso_hom_naturality (𝟙 X) (𝟙 X') g
        rw [id_tensorHom_id, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
          MonoidalLeftAction.id_actionHom] at h1
        exact h1 }
  have hL := Q.toBimodCatB.leftAction_bilinear.1
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext (hL (X ⊗ X')) ((hL X').comp k (hL X)) ζ η
    fun m n => by
      have h3 := (hζ m n).trans (h.leftIso_associativity c₁ c₁' c₂ c₂' m n)
      have h4 := (cancel_epi (h.leftIso (c₁ ⊗ c₁') (c₂ ⊗ c₂') m n).hom).1 h3
      exact (cancel_epi (δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (c₁', c₂') ⊵ₗ
            (h.functor.functor.obj m).obj n)).1 h4
  exact congrArg (fun t => t.app q) h2

/-- The unitor of the left action on a horizontal composite is determined by those of `M` and `N`:
a natural transformation from `𝟙 ⊙ₗ -` to the identity that is made at the objects `m ⊠ n` of the
two unitors is that of the composite. -/
theorem HComposite.leftUnitor_unique (h : HComposite M N cC cD Q)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (𝟙_ CC.carrier) ⟶ 𝟭 Q.carrier)
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.leftIso (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) m n).hom ≫
          (η (Functor.uncurry.obj cC.balanced.functor) ⊵ₗ (h.functor.functor.obj m).obj n) ≫
            ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (λₗ m).hom).app (𝟙_ C₂.carrier ⊙ₗ n) ≫
          (h.functor.functor.obj m).map (λₗ n).hom)
    (q : Q.carrier) : ζ.app q = (λₗ q).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let ξ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj (𝟙_ CC.carrier) ⟶
      𝟭 Q.carrier :=
    { app := fun q => (λₗ q).hom
      naturality := fun _ _ g => (MonoidalLeftAction.actionUnitIso_hom_naturality g).symm }
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext
    (Q.toBimodCatB.leftAction_bilinear.1 (𝟙_ CC.carrier)) (isCocontinuousLinear_id k) ζ ξ
    fun m n => (cancel_epi (η (Functor.uncurry.obj cC.balanced.functor) ⊵ₗ
      (h.functor.functor.obj m).obj n)).1 ((cancel_epi (h.leftIso _ _ m n).hom).1
        ((hζ m n).trans (h.leftIso_unitality m n).symm))
  exact congrArg (fun t => t.app q) h2

/-- The associator of the right action on a horizontal composite is determined by those of `M` and
`N`: a natural transformation from `- ⊙ᵣ ((d₁ ⊠ d₂) ⊗ (d₁' ⊠ d₂'))` to
`(- ⊙ᵣ (d₁ ⊠ d₂)) ⊙ᵣ (d₁' ⊠ d₂')` that is made at the objects `m ⊠ n` of the two associators is
that of the composite. -/
theorem HComposite.rightAssoc_unique (h : HComposite M N cC cD Q) (d₁ d₁' : D₁.carrier)
    (d₂ d₂' : D₂.carrier)
    (ζ : (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj d₁).obj d₂ ⊗ (cD.balanced.functor.obj d₁').obj d₂') ⟶
        (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
            ((cD.balanced.functor.obj d₁).obj d₂) ⋙
          (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
            ((cD.balanced.functor.obj d₁').obj d₂'))
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.rightIso m n (d₁ ⊗ d₁') (d₂ ⊗ d₂')).hom ≫
          ((h.functor.functor.obj m).obj n ⊴ᵣ
            δ (Functor.uncurry.obj cD.balanced.functor) (d₁, d₂) (d₁', d₂')) ≫
            ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (αᵣ m d₁ d₁').hom).app (n ⊙ᵣ (d₂ ⊗ d₂')) ≫
          (h.functor.functor.obj ((m ⊙ᵣ d₁) ⊙ᵣ d₁')).map (αᵣ n d₂ d₂').hom ≫
            (h.rightIso (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) d₁' d₂').hom ≫
              ((h.rightIso m n d₁ d₂).hom ⊵ᵣ (cD.balanced.functor.obj d₁').obj d₂'))
    (q : Q.carrier) :
    ζ.app q = (αᵣ q ((cD.balanced.functor.obj d₁).obj d₂)
      ((cD.balanced.functor.obj d₁').obj d₂')).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let Y := (cD.balanced.functor.obj d₁).obj d₂
  let Y' := (cD.balanced.functor.obj d₁').obj d₂'
  let ξ : (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj (Y ⊗ Y') ⟶
      (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj Y ⋙
        (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj Y' :=
    { app := fun q => (αᵣ q Y Y').hom
      naturality := fun q q' g => by
        have h1 := MonoidalRightAction.actionAssocIso_hom_naturality g (𝟙 Y) (𝟙 Y')
        rw [id_tensorHom_id, MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
          MonoidalRightAction.actionHom_id] at h1
        exact h1 }
  have hR := Q.toBimodCatB.rightAction_bilinear.1
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext (hR (Y ⊗ Y')) ((hR Y).comp k (hR Y')) ζ ξ
    fun m n => (cancel_epi ((h.functor.functor.obj m).obj n ⊴ᵣ
      δ (Functor.uncurry.obj cD.balanced.functor) (d₁, d₂) (d₁', d₂'))).1
        ((cancel_epi (h.rightIso m n (d₁ ⊗ d₁') (d₂ ⊗ d₂')).hom).1
          ((hζ m n).trans (h.rightIso_associativity m n d₁ d₁' d₂ d₂')))
  exact congrArg (fun t => t.app q) h2

/-- The unitor of the right action on a horizontal composite is determined by those of `M` and
`N`. -/
theorem HComposite.rightUnitor_unique (h : HComposite M N cC cD Q)
    (ζ : (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj (𝟙_ DD.carrier) ⟶ 𝟭 Q.carrier)
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.rightIso m n (𝟙_ D₁.carrier) (𝟙_ D₂.carrier)).hom ≫
          ((h.functor.functor.obj m).obj n ⊴ᵣ η (Functor.uncurry.obj cD.balanced.functor)) ≫
            ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ D₂.carrier) ≫
          (h.functor.functor.obj m).map (ρᵣ n).hom)
    (q : Q.carrier) : ζ.app q = (ρᵣ q).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  let ξ : (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj (𝟙_ DD.carrier) ⟶
      𝟭 Q.carrier :=
    { app := fun q => (ρᵣ q).hom
      naturality := fun _ _ g => (MonoidalRightAction.actionUnitIso_hom_naturality g).symm }
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext
    (Q.toBimodCatB.rightAction_bilinear.1 (𝟙_ DD.carrier)) (isCocontinuousLinear_id k) ζ ξ
    fun m n => (cancel_epi ((h.functor.functor.obj m).obj n ⊴ᵣ
      η (Functor.uncurry.obj cD.balanced.functor))).1 ((cancel_epi (h.rightIso m n _ _).hom).1
        ((hζ m n).trans (h.rightIso_unitality m n).symm))
  exact congrArg (fun t => t.app q) h2

/-- How the balancing of the composite `CC` acts on a horizontal composite is determined by the
centered structure of `M`: a natural transformation from `((c₁ ⊙ᵣ a) ⊠ c₂) ⊙ₗ -` to
`(c₁ ⊠ (a ⊙ₗ c₂)) ⊙ₗ -` that at the objects `m ⊠ n` passes `a` across `m` by that structure and
then from `m` to `n` is the action of the balancing. -/
theorem HComposite.balancing_action_unique (h : HComposite M N cC cD Q) (c₁ : C₁.carrier)
    (a : A₂.carrier) (c₂ : C₂.carrier)
    (ζ : (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj (c₁ ⊙ᵣ a)).obj c₂) ⟶
        (MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj c₁).obj (a ⊙ₗ c₂)))
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.leftIso (c₁ ⊙ᵣ a) c₂ m n).hom ≫ ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map ((αₗ c₁ (C₁.right.obj a).1 m).hom ≫
              (c₁ ⊴ₗ (M.centering (𝟙_ A₁.carrier, a) m).hom) ≫
                (TensorCat.BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj a).1).inv)).app
            (c₂ ⊙ₗ n) ≫
          (h.functor.balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
            (h.functor.functor.obj (c₁ ⊙ₗ m)).map (αₗ (C₂.left.obj a).1 c₂ n).inv ≫
              (h.leftIso c₁ (a ⊙ₗ c₂) m n).hom)
    (q : Q.carrier) : ζ.app q = (cC.balanced.balancing c₁ a c₂).hom ⊵ₗ q := by
  have := Q.toBimodCatB.isLocallyPresentable
  have hL := Q.toBimodCatB.leftAction_bilinear.1
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext (hL _) (hL _) ζ
    ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).map
      (cC.balanced.balancing c₁ a c₂).hom)
    fun m n => (cancel_epi (h.leftIso (c₁ ⊙ᵣ a) c₂ m n).hom).1
      ((hζ m n).trans (h.leftIso_balancing c₁ a c₂ m n).symm)
  exact congrArg (fun t => t.app q) h2

/-- How the balancing of the composite `DD` acts on a horizontal composite is determined by the
centered structure of `N`. -/
theorem HComposite.action_balancing_unique (h : HComposite M N cC cD Q) (d₁ : D₁.carrier)
    (a : A₂.carrier) (d₂ : D₂.carrier)
    (ζ : (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj (d₁ ⊙ᵣ a)).obj d₂) ⟶
        (MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj d₁).obj (a ⊙ₗ d₂)))
    (hζ : ∀ (m : M.carrier) (n : N.carrier),
      (h.rightIso m n (d₁ ⊙ᵣ a) d₂).hom ≫ ζ.app ((h.functor.functor.obj m).obj n) =
        (h.functor.functor.map (αᵣ m d₁ (D₁.right.obj a).1).hom).app (n ⊙ᵣ d₂) ≫
          (h.functor.balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
            (h.functor.functor.obj (m ⊙ᵣ d₁)).map
                ((TensorCat.BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
                  ((N.centering (a, 𝟙_ A₃.bop.carrier) n).hom ⊵ᵣ d₂) ≫
                    (αᵣ n (D₂.left.obj a).1 d₂).inv) ≫
              (h.rightIso m n d₁ (a ⊙ₗ d₂)).hom)
    (q : Q.carrier) : ζ.app q = q ⊴ᵣ (cD.balanced.balancing d₁ a d₂).hom := by
  have := Q.toBimodCatB.isLocallyPresentable
  have hR := Q.toBimodCatB.rightAction_bilinear.1
  have h2 := h.isRelativeDeligneKellyProduct.natTrans_ext (hR _) (hR _) ζ
    ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).map
      (cD.balanced.balancing d₁ a d₂).hom)
    fun m n => (cancel_epi (h.rightIso m n (d₁ ⊙ᵣ a) d₂).hom).1
      ((hζ m n).trans (h.rightIso_balancing m n d₁ a d₂).symm)
  exact congrArg (fun t => t.app q) h2

variable {M' : CenteredBimod C₁ D₁} {N' : CenteredBimod C₂ D₂}

/-- The underlying functor of a centered bimodule functor is cocontinuous and linear. -/
theorem Hom.isCocontinuousLinear_toFunctor {A B : BrTensCat k} {C D : CentralAlg A B}
    {P P' : CenteredBimod C D} (H : P ⟶ P') :
    IsCocontinuousLinear k H.toHom.toBimoduleFunctor.toFunctor :=
  ⟨H.toHom.toBimoduleFunctor.isRightExactLinear.1,
    H.toHom.toBimoduleFunctor.isRightExactLinear.2.1, H.toHom.preservesColimits⟩

/-- The functor induced on horizontal composites by two centered bimodule functors is unique
up to isomorphism: two centered bimodule functors induced by the same pair have isomorphic
underlying functors. -/
theorem IsHInducedFunctor.nonempty_iso {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'}
    (h : IsHInducedFunctor c c' F G H) (h' : IsHInducedFunctor c c' F G H') :
    Nonempty (H.toHom.toBimoduleFunctor.toFunctor ≅ H'.toHom.toBimoduleFunctor.toFunctor) := by
  obtain ⟨e, he, hb, -, -⟩ := h
  obtain ⟨e', he', hb', -, -⟩ := h'
  have := Q'.toBimodCatB.isLocallyPresentable
  have hH := Hom.isCocontinuousLinear_toFunctor H
  have hH' := Hom.isCocontinuousLinear_toFunctor H'
  refine c.isRelativeDeligneKellyProduct.factorization_unique hH hH'
    (TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => e m n ≪≫ (e' m n).symm) ?_)
        ?_) ?_)
  · intro n n' g
    have hid : (c.functor.functor.map (𝟙 m)).app n ≫ (c.functor.functor.obj m).map g =
        (c.functor.functor.obj m).map g := by simp
    have w := he (𝟙 m) g
    have w' := he' (𝟙 m) g
    rw [hid] at w w'
    exact PrTensorLemmas.comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  · intro m m' f
    ext n
    have hid : (c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map (𝟙 n) =
        (c.functor.functor.map f).app n := by simp
    have w := he f (𝟙 n)
    have w' := he' f (𝟙 n)
    rw [hid] at w w'
    exact PrTensorLemmas.comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  · intro m a n
    exact PrTensorLemmas.comp_trans_symm_hom_eq_of_comp _ _ _ _ _ _ _
      ((c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
        (μₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n)) _
      (((c'.functor.functor.obj _).map_comp _ _).symm.trans
        ((congrArg (c'.functor.functor.obj _).map (Functor.LeftLinear.δₗ_comp_μₗ
          G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n)).trans
          ((c'.functor.functor.obj _).map_id _)))
      (hb m a n) (hb' m a n)

/-- Induced functors compose: if `H` is induced by `F` and `G` and `H'` is induced by `F'`
and `G'` on horizontal composites, then `H ≫ H'` is induced by `F ≫ F'` and `G ≫ G'`, with
comparison isomorphism `H' (H (m ⊠ n)) ≅ H' (F m ⊠ G n) ≅ F' (F m) ⊠ G' (G n)`. -/
theorem IsHInducedFunctor.comp {M'' : CenteredBimod C₁ D₁} {N'' : CenteredBimod C₂ D₂}
    {Q'' : CenteredBimod CC DD} {c : HComposite M N cC cD Q} {c' : HComposite M' N' cC cD Q'}
    {c'' : HComposite M'' N'' cC cD Q''} {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''}
    {G' : N' ⟶ N''} {H' : Q' ⟶ Q''} (h : IsHInducedFunctor c c' F G H)
    (h' : IsHInducedFunctor c' c'' F' G' H') :
    IsHInducedFunctor c c'' (F ≫ F') (G ≫ G') (H ≫ H') := by
  obtain ⟨e, hnat, hbal, hleft, hright⟩ := h
  obtain ⟨e', hnat', hbal', hleft', hright'⟩ := h'
  have hl' : ∀ {m m' : M'.carrier} (f : m ⟶ m') (n : N'.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.map ((c'.functor.functor.map f).app n) ≫
          (e' m' n).hom =
        (e' m n).hom ≫
          (c''.functor.functor.map (F'.toHom.toBimoduleFunctor.toFunctor.map f)).app
            (G'.toHom.toBimoduleFunctor.toFunctor.obj n) := by
    intro m m' f n
    simpa using hnat' f (𝟙 n)
  have hr' : ∀ (m : M'.carrier) {n n' : N'.carrier} (g : n ⟶ n'),
      H'.toHom.toBimoduleFunctor.toFunctor.map ((c'.functor.functor.obj m).map g) ≫
          (e' m n').hom =
        (e' m n).hom ≫
          (c''.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
            (G'.toHom.toBimoduleFunctor.toFunctor.map g) := by
    intro m n n' g
    simpa using hnat' (𝟙 m) g
  refine ⟨fun m n => H'.toHom.toBimoduleFunctor.toFunctor.mapIso (e m n) ≪≫ e' _ _,
    ?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    change H'.toHom.toBimoduleFunctor.toFunctor.map (H.toHom.toBimoduleFunctor.toFunctor.map
          ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g)) ≫
        H'.toHom.toBimoduleFunctor.toFunctor.map (e m' n').hom ≫ (e' _ _).hom =
      (H'.toHom.toBimoduleFunctor.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ≫
        (c''.functor.functor.map (F'.toHom.toBimoduleFunctor.toFunctor.map
            (F.toHom.toBimoduleFunctor.toFunctor.map f))).app _ ≫
          (c''.functor.functor.obj _).map (G'.toHom.toBimoduleFunctor.toFunctor.map
            (G.toHom.toBimoduleFunctor.toFunctor.map g))
    rw [← Functor.map_comp_assoc, hnat f g, Functor.map_comp_assoc, Category.assoc,
      hnat' (F.toHom.toBimoduleFunctor.toFunctor.map f)
        (G.toHom.toBimoduleFunctor.toFunctor.map g)]
  · intro m a n
    change H'.toHom.toBimoduleFunctor.toFunctor.map (H.toHom.toBimoduleFunctor.toFunctor.map
          (c.functor.balancing m a n).hom) ≫
        (H'.toHom.toBimoduleFunctor.toFunctor.map (e m (a ⊙ₗ n)).hom ≫ (e' _ _).hom) ≫
          (c''.functor.functor.obj _).map
            (G'.toHom.toBimoduleFunctor.toFunctor.map
                (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) ≫
              δₗ G'.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 _) =
      (H'.toHom.toBimoduleFunctor.toFunctor.map (e (m ⊙ᵣ a) n).hom ≫ (e' _ _).hom) ≫
        (c''.functor.functor.map
            (F'.toHom.toBimoduleFunctor.toFunctor.map
                (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1) ≫
              δᵣ F'.toHom.toBimoduleFunctor.toFunctor _ (D₁.right.obj a).1)).app _ ≫
          (c''.functor.balancing _ a _).hom
    simp only [Functor.map_comp, NatTrans.comp_app]
    exact PrTensorLemmas.comp_induced_square _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hbal m a n) (hr' _ _) (hl' _ _) (hbal' _ a _)
  · intro c₁ c₂ m n
    change H'.toHom.toBimoduleFunctor.toFunctor.map (H.toHom.toBimoduleFunctor.toFunctor.map
          (c.leftIso c₁ c₂ m n).hom) ≫
        (H'.toHom.toBimoduleFunctor.toFunctor.map
              (δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
                ((c.functor.functor.obj m).obj n)) ≫
            δₗ H'.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂) _) ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ
            (H'.toHom.toBimoduleFunctor.toFunctor.map (e m n).hom ≫ (e' _ _).hom)) =
      (H'.toHom.toBimoduleFunctor.toFunctor.map (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫ (e' _ _).hom) ≫
        (c''.functor.functor.map
            (F'.toHom.toBimoduleFunctor.toFunctor.map
                (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m) ≫
              δₗ F'.toHom.toBimoduleFunctor.toFunctor c₁ _)).app _ ≫
          (c''.functor.functor.obj _).map
              (G'.toHom.toBimoduleFunctor.toFunctor.map
                  (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
                δₗ G'.toHom.toBimoduleFunctor.toFunctor c₂ _) ≫
            (c''.leftIso c₁ c₂ _ _).hom
    simp only [Functor.map_comp, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp]
    exact PrTensorLemmas.comp_induced_lineator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hleft c₁ c₂ m n) (δₗ_naturality_right _ _ _).symm (hleft' c₁ c₂ _ _) (hr' _ _) (hl' _ _)
      ((c''.functor.functor.map _).naturality _)
  · intro m n d₁ d₂
    change H'.toHom.toBimoduleFunctor.toFunctor.map (H.toHom.toBimoduleFunctor.toFunctor.map
          (c.rightIso m n d₁ d₂).hom) ≫
        (H'.toHom.toBimoduleFunctor.toFunctor.map
              (δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
                ((cD.balanced.functor.obj d₁).obj d₂)) ≫
            δᵣ H'.toHom.toBimoduleFunctor.toFunctor _ ((cD.balanced.functor.obj d₁).obj d₂)) ≫
          ((H'.toHom.toBimoduleFunctor.toFunctor.map (e m n).hom ≫ (e' _ _).hom) ⊵ᵣ
            (cD.balanced.functor.obj d₁).obj d₂) =
      (H'.toHom.toBimoduleFunctor.toFunctor.map (e (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫ (e' _ _).hom) ≫
        (c''.functor.functor.map
            (F'.toHom.toBimoduleFunctor.toFunctor.map
                (δᵣ F.toHom.toBimoduleFunctor.toFunctor m d₁) ≫
              δᵣ F'.toHom.toBimoduleFunctor.toFunctor _ d₁)).app _ ≫
          (c''.functor.functor.obj _).map
              (G'.toHom.toBimoduleFunctor.toFunctor.map
                  (δᵣ G.toHom.toBimoduleFunctor.toFunctor n d₂) ≫
                δᵣ G'.toHom.toBimoduleFunctor.toFunctor _ d₂) ≫
            (c''.rightIso _ _ d₁ d₂).hom
    simp only [Functor.map_comp, NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft]
    exact PrTensorLemmas.comp_induced_lineator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hright m n d₁ d₂) (δᵣ_naturality_left _ _ _).symm (hright' _ _ d₁ d₂) (hr' _ _) (hl' _ _)
      ((c''.functor.functor.map _).naturality _)

/-- The right unit law for the functors induced on horizontal composites. Every centered
bimodule endofunctor `F` of the identity centered bimodule of a central algebra `C` is
induced, on the composite of the identity centered bimodules of `C` and of a regular central
algebra, by `F` itself and the identity functor: the isomorphisms `F (m ⊠ n) ≅ F m ⊠ n` are
the right lineators of `F` at the values `F_C (𝟙 ⊠ n)` of the central functor, and the clause
for the left lineators holds because `F` commutes with the centered structures. -/
theorem isHInducedFunctor_rightUnit (C : CentralAlg A₁ A₂) (R : CentralAlg.Regular A₂)
    (F : regular C ⟶ regular C) :
    IsHInducedFunctor (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      F (𝟙 (regular R.toCentralAlg)) F := by
  let cC := CentralAlg.Composite.rightUnit C R
  let Φ : C.carrier ⥤ C.carrier := F.toHom.toBimoduleFunctor.toFunctor
  let _ : Φ.LeftLinear C.carrier := F.toHom.toBimoduleFunctor.leftLinear
  let _ : Φ.RightLinear C.carrier := F.toHom.toBimoduleFunctor.rightLinear
  refine ⟨fun (m : C.carrier) (n : A₂.carrier) =>
    (Functor.RightLinear.μᵣIso Φ m (C.right.obj n).1).symm,
    ?_, ?_, ?_, ?_⟩
  · intro (m : C.carrier) (m' : C.carrier) (n : A₂.carrier) (n' : A₂.carrier)
      (f : (m : C.carrier) ⟶ m') (g : (n : A₂.carrier) ⟶ n')
    change Φ.map (f ▷ (C.right.obj n).1 ≫ m' ◁ (C.right.map g).f) ≫ δᵣ Φ m' (C.right.obj n').1 =
      δᵣ Φ m (C.right.obj n).1 ≫ Φ.map f ▷ (C.right.obj n).1 ≫ Φ.obj m' ◁ (C.right.map g).f
    rw [Φ.map_comp, Category.assoc, PrTensorLemmas.map_whiskerLeft_comp_δᵣ,
      PrTensorLemmas.map_whiskerRight_comp_δᵣ_assoc]
  · intro (m : C.carrier) a (n : A₂.carrier)
    have hb : ∀ m' : C.carrier, (cC.balanced.balancing m' a n).hom =
        (α_ m' (C.right.obj a).1 (C.right.obj n).1).hom ≫
          m' ◁ (μ C.right a n ≫ C.right.map (R.leftFunctorIso.inv.app a ▷ n)).f := fun m' =>
      PrTensorLemmas.centralRightAction_twistedBalancing_hom C.right R.leftFunctor
        R.leftFunctorIso m' a n
    have key : Φ.map (cC.balanced.balancing m a n).hom ≫
        δᵣ Φ m (C.right.obj (R.leftFunctor.obj a ⊗ n)).1 =
      δᵣ Φ (m ⊗ (C.right.obj a).1) (C.right.obj n).1 ≫
        δᵣ Φ m (C.right.obj a).1 ▷ (C.right.obj n).1 ≫
          (cC.balanced.balancing (Φ.obj m) a n).hom :=
      (congrArg (fun t => Φ.map t ≫ δᵣ Φ m (C.right.obj (R.leftFunctor.obj a ⊗ n)).1)
        (hb m)).trans
        ((PrTensorLemmas.map_associator_whiskerLeft_comp_δᵣ Φ m (C.right.obj a).1
          (C.right.obj n).1
          (μ C.right a n ≫ C.right.map (R.leftFunctorIso.inv.app a ▷ n)).f).trans
          (congrArg (fun t => δᵣ Φ (m ⊗ (C.right.obj a).1) (C.right.obj n).1 ≫
            δᵣ Φ m (C.right.obj a).1 ▷ (C.right.obj n).1 ≫ t) (hb (Φ.obj m)).symm))
    exact (congrArg (Φ.map (cC.balanced.balancing m a n).hom ≫ ·)
      ((congrArg (δᵣ Φ m (C.right.obj (R.leftFunctor.obj a ⊗ n)).1 ≫ ·)
        ((cC.balanced.functor.obj (Φ.obj m)).map_id _)).trans (Category.comp_id _))).trans key
  · intro (c₁ : C.carrier) (c₂ : R.toCentralAlg.carrier) (m : C.carrier)
      (n : R.toCentralAlg.carrier)
    have hmid : ∀ c m d : C.carrier, Φ.map (α_ c m d).hom ≫ δₗ Φ c (m ⊗ d) ≫ c ◁ δᵣ Φ m d =
        δᵣ Φ (c ⊗ m) d ≫ δₗ Φ c m ▷ d ≫ (α_ c (Φ.obj m) d).hom :=
      F.toHom.toBimoduleFunctor.middle
    have hz : Φ.map ((C.right.obj c₂).2.β m).hom ≫ δᵣ Φ m (C.right.obj c₂).1 =
        δₗ Φ (C.right.obj c₂).1 m ≫ ((C.right.obj c₂).2.β (Φ.obj m)).hom :=
      F.centering_comm (𝟙_ A₁.carrier, c₂) m
    have hδ : ∀ m' : C.carrier,
        δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (m', n) =
          (c₁ ⊗ m') ◁ (δ C.right c₂ n).f ≫
            PrTensorLemmas.actCenterδ c₁ (C.right.obj c₂) m' (C.right.obj n) := fun m' =>
      PrTensorLemmas.actFunctorMonoidal_δ C.right c₁ c₂ m' n
    have key : Φ.map (δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (m, n)) ≫
        δₗ Φ (c₁ ⊗ (C.right.obj c₂).1) (m ⊗ (C.right.obj n).1) ≫
          (c₁ ⊗ (C.right.obj c₂).1) ◁ δᵣ Φ m (C.right.obj n).1 =
      δᵣ Φ (c₁ ⊗ m) (C.right.obj (c₂ ⊗ n)).1 ≫ δₗ Φ c₁ m ▷ (C.right.obj (c₂ ⊗ n)).1 ≫
        δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (Φ.obj m, n) :=
      (congrArg (fun t => Φ.map t ≫ δₗ Φ (c₁ ⊗ (C.right.obj c₂).1) (m ⊗ (C.right.obj n).1) ≫
          (c₁ ⊗ (C.right.obj c₂).1) ◁ δᵣ Φ m (C.right.obj n).1) (hδ m)).trans
        ((PrTensorLemmas.map_whiskerLeft_actCenterδ_comp_δₗ Φ hmid c₁ (C.right.obj c₂) m
          (C.right.obj n) hz (δ C.right c₂ n).f).trans
          (congrArg (fun t => δᵣ Φ (c₁ ⊗ m) (C.right.obj (c₂ ⊗ n)).1 ≫
            δₗ Φ c₁ m ▷ (C.right.obj (c₂ ⊗ n)).1 ≫ t) (hδ (Φ.obj m)).symm))
    change Φ.map (δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (m, n)) ≫
        δₗ Φ (c₁ ⊗ (C.right.obj c₂).1) (m ⊗ (C.right.obj n).1) ≫
          (c₁ ⊗ (C.right.obj c₂).1) ◁ δᵣ Φ m (C.right.obj n).1 =
      δᵣ Φ (c₁ ⊗ m) (C.right.obj (c₂ ⊗ n)).1 ≫ δₗ Φ c₁ m ▷ (C.right.obj (c₂ ⊗ n)).1 ≫
        (cC.balanced.functor.obj (c₁ ⊗ Φ.obj m)).map (𝟙 (c₂ ⊗ n)) ≫
          δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (Φ.obj m, n)
    exact key.trans (congrArg (fun t => δᵣ Φ (c₁ ⊗ m) (C.right.obj (c₂ ⊗ n)).1 ≫
      δₗ Φ c₁ m ▷ (C.right.obj (c₂ ⊗ n)).1 ≫ t)
      ((congrArg (· ≫ δ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (Φ.obj m, n))
        ((cC.balanced.functor.obj (c₁ ⊗ Φ.obj m)).map_id (c₂ ⊗ n))).trans
          (Category.id_comp _)).symm)
  · intro (m : C.carrier) (n : R.toCentralAlg.carrier) (d₁ : C.carrier)
      (d₂ : R.toCentralAlg.carrier)
    have hδ : ∀ m' : C.carrier,
        δ (Functor.uncurry.obj cC.balanced.functor) (m', n) (d₁, d₂) =
          (m' ⊗ d₁) ◁ (δ C.right n d₂).f ≫
            PrTensorLemmas.actCenterδ m' (C.right.obj n) d₁ (C.right.obj d₂) := fun m' =>
      PrTensorLemmas.actFunctorMonoidal_δ C.right m' n d₁ d₂
    have key : Φ.map (δ (Functor.uncurry.obj cC.balanced.functor) (m, n) (d₁, d₂)) ≫
        δᵣ Φ (m ⊗ (C.right.obj n).1) (d₁ ⊗ (C.right.obj d₂).1) ≫
          δᵣ Φ m (C.right.obj n).1 ▷ (d₁ ⊗ (C.right.obj d₂).1) =
      δᵣ Φ (m ⊗ d₁) (C.right.obj (n ⊗ d₂)).1 ≫ δᵣ Φ m d₁ ▷ (C.right.obj (n ⊗ d₂)).1 ≫
        δ (Functor.uncurry.obj cC.balanced.functor) (Φ.obj m, n) (d₁, d₂) :=
      (congrArg (fun t => Φ.map t ≫ δᵣ Φ (m ⊗ (C.right.obj n).1) (d₁ ⊗ (C.right.obj d₂).1) ≫
          δᵣ Φ m (C.right.obj n).1 ▷ (d₁ ⊗ (C.right.obj d₂).1)) (hδ m)).trans
        ((PrTensorLemmas.map_whiskerLeft_actCenterδ_comp_δᵣ Φ m (C.right.obj n) d₁
          (C.right.obj d₂) (δ C.right n d₂).f).trans
          (congrArg (fun t => δᵣ Φ (m ⊗ d₁) (C.right.obj (n ⊗ d₂)).1 ≫
            δᵣ Φ m d₁ ▷ (C.right.obj (n ⊗ d₂)).1 ≫ t) (hδ (Φ.obj m)).symm))
    change Φ.map (δ (Functor.uncurry.obj cC.balanced.functor) (m, n) (d₁, d₂)) ≫
        δᵣ Φ (m ⊗ (C.right.obj n).1) (d₁ ⊗ (C.right.obj d₂).1) ≫
          δᵣ Φ m (C.right.obj n).1 ▷ (d₁ ⊗ (C.right.obj d₂).1) =
      δᵣ Φ (m ⊗ d₁) (C.right.obj (n ⊗ d₂)).1 ≫ δᵣ Φ m d₁ ▷ (C.right.obj (n ⊗ d₂)).1 ≫
        (cC.balanced.functor.obj (Φ.obj m ⊗ d₁)).map (𝟙 (n ⊗ d₂)) ≫
          δ (Functor.uncurry.obj cC.balanced.functor) (Φ.obj m, n) (d₁, d₂)
    exact key.trans (congrArg (fun t => δᵣ Φ (m ⊗ d₁) (C.right.obj (n ⊗ d₂)).1 ≫
      δᵣ Φ m d₁ ▷ (C.right.obj (n ⊗ d₂)).1 ≫ t)
      ((congrArg (· ≫ δ (Functor.uncurry.obj cC.balanced.functor) (Φ.obj m, n) (d₁, d₂))
        ((cC.balanced.functor.obj (Φ.obj m ⊗ d₁)).map_id (n ⊗ d₂))).trans
          (Category.id_comp _)).symm)

/-- An induced functor carries the lineators of the functors inducing it. For a monoidal
natural automorphism `τ` of the identity functor of a central algebra `C` that is the
identity on the values of the central functor, the identity functor of `C` with left
lineator `τ_c ▷ m` is induced, on the composite of the identity centered bimodules of `C`
and of a regular central algebra, by itself and the identity functor. -/
theorem isHInducedFunctor_twistedIdHom (C : CentralAlg A₁ A₂) (R : CentralAlg.Regular A₂)
    (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A₁.carrier × A₂.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _) :
    IsHInducedFunctor (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      (PrTensorLemmas.twistedIdHom C τ hτ) (𝟙 (regular R.toCentralAlg))
      (PrTensorLemmas.twistedIdHom C τ hτ) :=
  isHInducedFunctor_rightUnit C R _

/-- For a commutative group `G`, the identity functor of the representations of `G` with the
left lineator twisted by the action of an element `g` is induced by itself and the identity
functor of the vector spaces, on the composite of the identity centered bimodules of the
representations of `G`, as a central algebra over the vector spaces, and of the vector
spaces. -/
theorem isHInducedFunctor_repVectTwistedIdHom {G : Type} [CommGroup G] (g : G) :
    IsHInducedFunctor (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.repVectTwistedIdHom k g)
      (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg))
      (PrTensorLemmas.repVectTwistedIdHom k g) :=
  @isHInducedFunctor_twistedIdHom k _ _ _ (PrTensorLemmas.repVectCentralAlg k G)
    (CentralAlg.Regular.canonical (BrTensCat.vect k))
    (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g)
    (PrTensorLemmas.isMonoidal_actionCentralAut g)
    (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g)

/-- The same on the right: the identity functor of `C` with right lineator `m ◁ τ_d` is
induced, on the composite of the identity centered bimodules of `C` and of a regular central
algebra, by itself and the identity functor. -/
theorem isHInducedFunctor_twistedIdHomRight (C : CentralAlg A₁ A₂) (R : CentralAlg.Regular A₂)
    (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A₁.carrier × A₂.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _) :
    IsHInducedFunctor (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      (HComposite.regular (CentralAlg.Composite.rightUnit C R))
      (PrTensorLemmas.twistedIdHomRight C τ hτ) (𝟙 (regular R.toCentralAlg))
      (PrTensorLemmas.twistedIdHomRight C τ hτ) :=
  isHInducedFunctor_rightUnit C R _

/-- For a commutative group `G`, the identity functor of the representations of `G` with the
right lineator twisted by the action of an element `g` is induced by itself and the identity
functor of the vector spaces, on the same composite. -/
theorem isHInducedFunctor_repVectTwistedIdHomRight {G : Type} [CommGroup G] (g : G) :
    IsHInducedFunctor (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.repVectTwistedIdHomRight k g)
      (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg))
      (PrTensorLemmas.repVectTwistedIdHomRight k g) :=
  @isHInducedFunctor_twistedIdHomRight k _ _ _ (PrTensorLemmas.repVectCentralAlg k G)
    (CentralAlg.Regular.canonical (BrTensCat.vect k))
    (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g)
    (PrTensorLemmas.isMonoidal_actionCentralAut g)
    (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g)

/-- The left lineator of an induced functor is determined by those of the functors inducing
it. For a composite `CC` of central algebras whose tensor product is braided, and a monoidal
natural automorphism `τ` of the identity functor of `CC` that is the identity on the values
of the central functor, the identity functor of `CC` with left lineator `τ_c ▷ m` is induced
by the identity functors on the composite of the identity centered bimodules only if `τ` is
the identity on all objects `c₁ ⊠ c₂`. -/
theorem IsHInducedFunctor.app_eq_id_of_twistedIdHom (cC : CentralAlg.Composite C₁ C₂ CC)
    [BraidedCategory CC.carrier] (τ : 𝟭 CC.carrier ≅ 𝟭 CC.carrier) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A₁.carrier × A₃.bop.carrier, τ.hom.app (CC.functor.obj p).1 = 𝟙 _)
    (h : IsHInducedFunctor (HComposite.regular cC) (HComposite.regular cC) (𝟙 (regular C₁))
      (𝟙 (regular C₂)) (PrTensorLemmas.twistedIdHom CC τ hτ))
    (c₁ : C₁.carrier) (c₂ : C₂.carrier) :
    τ.hom.app ((cC.balanced.functor.obj c₁).obj c₂) = 𝟙 _ := by
  obtain ⟨e, hnat, -, hl, hr⟩ := h
  let T : C₁.carrier × C₂.carrier ⥤ CC.carrier := Functor.uncurry.obj cC.balanced.functor
  let E : ∀ x : C₁.carrier × C₂.carrier, T.obj x ⟶ T.obj x := fun x => (e x.1 x.2).hom
  let eT : T ≅ T := NatIso.ofComponents (fun x => e x.1 x.2) (fun {x y} f => hnat f.1 f.2)
  refine PrTensorLemmas.eq_id_of_comp_δ_unit T eT (fun x => τ.hom.app (T.obj x)) (fun z => ?_)
    (fun x => ?_) (c₁, c₂)
  · have h1 : δ T (𝟙_ (C₁.carrier × C₂.carrier)) z ≫ 𝟙 _ ≫
        (E (𝟙_ (C₁.carrier × C₂.carrier)) ▷ T.obj z) =
        E (𝟙_ (C₁.carrier × C₂.carrier) ⊗ z) ≫
          (cC.balanced.functor.map (𝟙 (𝟙_ C₁.carrier ⊗ z.1))).app (𝟙_ C₂.carrier ⊗ z.2) ≫
            (cC.balanced.functor.obj (𝟙_ C₁.carrier ⊗ z.1)).map (𝟙 (𝟙_ C₂.carrier ⊗ z.2)) ≫
              δ T (𝟙_ (C₁.carrier × C₂.carrier)) z :=
      hr (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) z.1 z.2
    change δ T (𝟙_ (C₁.carrier × C₂.carrier)) z ≫ (E (𝟙_ (C₁.carrier × C₂.carrier)) ▷ T.obj z) =
      E (𝟙_ (C₁.carrier × C₂.carrier) ⊗ z) ≫ δ T (𝟙_ (C₁.carrier × C₂.carrier)) z
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h1
    exact h1.trans (congrArg (E _ ≫ ·) (Category.id_comp _))
  · have h1 : δ T x (𝟙_ (C₁.carrier × C₂.carrier)) ≫
        (τ.hom.app (T.obj x) ▷ T.obj (𝟙_ (C₁.carrier × C₂.carrier))) ≫
          (T.obj x ◁ E (𝟙_ (C₁.carrier × C₂.carrier))) =
        E (x ⊗ 𝟙_ (C₁.carrier × C₂.carrier)) ≫
          (cC.balanced.functor.map (𝟙 (x.1 ⊗ 𝟙_ C₁.carrier))).app (x.2 ⊗ 𝟙_ C₂.carrier) ≫
            (cC.balanced.functor.obj (x.1 ⊗ 𝟙_ C₁.carrier)).map (𝟙 (x.2 ⊗ 𝟙_ C₂.carrier)) ≫
              δ T x (𝟙_ (C₁.carrier × C₂.carrier)) :=
      hl x.1 x.2 (𝟙_ C₁.carrier) (𝟙_ C₂.carrier)
    change δ T x (𝟙_ (C₁.carrier × C₂.carrier)) ≫
        (τ.hom.app (T.obj x) ▷ T.obj (𝟙_ (C₁.carrier × C₂.carrier))) ≫
          (T.obj x ◁ E (𝟙_ (C₁.carrier × C₂.carrier))) =
      E (x ⊗ 𝟙_ (C₁.carrier × C₂.carrier)) ≫ δ T x (𝟙_ (C₁.carrier × C₂.carrier))
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h1
    exact h1.trans (congrArg (E _ ≫ ·) (Category.id_comp _))

/-- An induced functor has the induced left lineator. For a commutative group `G` and
`g ≠ 1`, the identity functor of the representations of `G`, with the left lineator twisted
by the action of `g`, is not induced by the identity functors on the composite of the
identity centered bimodules of the representations of `G`, as a central algebra over the
vector spaces, and of the vector spaces. -/
theorem not_isHInducedFunctor_repVectTwistedIdHom {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    ¬ IsHInducedFunctor (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G)))
      (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg))
      (PrTensorLemmas.repVectTwistedIdHom k g) := fun h =>
  PrTensorLemmas.actionCentralAut_hom_app_repVectComposite_ne_id k hg
    (@IsHInducedFunctor.app_eq_id_of_twistedIdHom k _ _ _ _ _ _ _
      (PrTensorLemmas.repVectComposite k G)
      (inferInstance : BraidedCategory (Action (ModuleCat.{u} k) G))
      (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g)
      (PrTensorLemmas.isMonoidal_actionCentralAut g)
      (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g) h
      (PrTensorLemmas.functionRep k G) (𝟙_ (ModuleCat.{u} k)))

/-- The right lineator of an induced functor is determined by those of the functors inducing
it. For a composite `CC` of central algebras whose tensor product is braided, and a monoidal
natural automorphism `τ` of the identity functor of `CC` that is the identity on the values
of the central functor, the identity functor of `CC` with right lineator `m ◁ τ_d` is
induced by the identity functors on the composite of the identity centered bimodules only if
`τ` is the identity on all objects `d₁ ⊠ d₂`. -/
theorem IsHInducedFunctor.app_eq_id_of_twistedIdHomRight (cC : CentralAlg.Composite C₁ C₂ CC)
    [BraidedCategory CC.carrier] (τ : 𝟭 CC.carrier ≅ 𝟭 CC.carrier) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A₁.carrier × A₃.bop.carrier, τ.hom.app (CC.functor.obj p).1 = 𝟙 _)
    (h : IsHInducedFunctor (HComposite.regular cC) (HComposite.regular cC) (𝟙 (regular C₁))
      (𝟙 (regular C₂)) (PrTensorLemmas.twistedIdHomRight CC τ hτ))
    (d₁ : C₁.carrier) (d₂ : C₂.carrier) :
    τ.hom.app ((cC.balanced.functor.obj d₁).obj d₂) = 𝟙 _ := by
  obtain ⟨e, hnat, -, hl, hr⟩ := h
  let T : C₁.carrier × C₂.carrier ⥤ CC.carrier := Functor.uncurry.obj cC.balanced.functor
  let E : ∀ x : C₁.carrier × C₂.carrier, T.obj x ⟶ T.obj x := fun x => (e x.1 x.2).hom
  let eT : T ≅ T := NatIso.ofComponents (fun x => e x.1 x.2) (fun {x y} f => hnat f.1 f.2)
  refine PrTensorLemmas.eq_id_of_comp_δ_unit' T eT (fun z => τ.hom.app (T.obj z)) (fun x => ?_)
    (fun z => ?_) (d₁, d₂)
  · have h1 : δ T x (𝟙_ (C₁.carrier × C₂.carrier)) ≫ 𝟙 _ ≫
        (T.obj x ◁ E (𝟙_ (C₁.carrier × C₂.carrier))) =
        E (x ⊗ 𝟙_ (C₁.carrier × C₂.carrier)) ≫
          (cC.balanced.functor.map (𝟙 (x.1 ⊗ 𝟙_ C₁.carrier))).app (x.2 ⊗ 𝟙_ C₂.carrier) ≫
            (cC.balanced.functor.obj (x.1 ⊗ 𝟙_ C₁.carrier)).map (𝟙 (x.2 ⊗ 𝟙_ C₂.carrier)) ≫
              δ T x (𝟙_ (C₁.carrier × C₂.carrier)) :=
      hl x.1 x.2 (𝟙_ C₁.carrier) (𝟙_ C₂.carrier)
    change δ T x (𝟙_ (C₁.carrier × C₂.carrier)) ≫
        (T.obj x ◁ E (𝟙_ (C₁.carrier × C₂.carrier))) =
      E (x ⊗ 𝟙_ (C₁.carrier × C₂.carrier)) ≫ δ T x (𝟙_ (C₁.carrier × C₂.carrier))
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h1
    exact h1.trans (congrArg (E _ ≫ ·) (Category.id_comp _))
  · have h1 : δ T (𝟙_ (C₁.carrier × C₂.carrier)) z ≫
        (T.obj (𝟙_ (C₁.carrier × C₂.carrier)) ◁ τ.hom.app (T.obj z)) ≫
          (E (𝟙_ (C₁.carrier × C₂.carrier)) ▷ T.obj z) =
        E (𝟙_ (C₁.carrier × C₂.carrier) ⊗ z) ≫
          (cC.balanced.functor.map (𝟙 (𝟙_ C₁.carrier ⊗ z.1))).app (𝟙_ C₂.carrier ⊗ z.2) ≫
            (cC.balanced.functor.obj (𝟙_ C₁.carrier ⊗ z.1)).map (𝟙 (𝟙_ C₂.carrier ⊗ z.2)) ≫
              δ T (𝟙_ (C₁.carrier × C₂.carrier)) z :=
      hr (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) z.1 z.2
    change δ T (𝟙_ (C₁.carrier × C₂.carrier)) z ≫
        (T.obj (𝟙_ (C₁.carrier × C₂.carrier)) ◁ τ.hom.app (T.obj z)) ≫
          (E (𝟙_ (C₁.carrier × C₂.carrier)) ▷ T.obj z) =
      E (𝟙_ (C₁.carrier × C₂.carrier) ⊗ z) ≫ δ T (𝟙_ (C₁.carrier × C₂.carrier)) z
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h1
    exact h1.trans (congrArg (E _ ≫ ·) (Category.id_comp _))

/-- An induced functor has the induced right lineator. For a commutative group `G` and
`g ≠ 1`, the identity functor of the representations of `G`, with the right lineator twisted
by the action of `g`, is not induced by the identity functors on the composite of the
identity centered bimodules of the representations of `G`, as a central algebra over the
vector spaces, and of the vector spaces. -/
theorem not_isHInducedFunctor_repVectTwistedIdHomRight {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    ¬ IsHInducedFunctor (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (HComposite.regular (PrTensorLemmas.repVectComposite k G))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G)))
      (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg))
      (PrTensorLemmas.repVectTwistedIdHomRight k g) := fun h =>
  PrTensorLemmas.actionCentralAut_hom_app_repVectComposite_ne_id k hg
    (@IsHInducedFunctor.app_eq_id_of_twistedIdHomRight k _ _ _ _ _ _ _
      (PrTensorLemmas.repVectComposite k G)
      (inferInstance : BraidedCategory (Action (ModuleCat.{u} k) G))
      (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g)
      (PrTensorLemmas.isMonoidal_actionCentralAut g)
      (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g) h
      (PrTensorLemmas.functionRep k G) (𝟙_ (ModuleCat.{u} k)))

/-- Isomorphisms that compare `H` with `F` and `G` on the objects `m ⊠ n` and respect the left
lineators respect the balancings at the objects `c₁ ⊙ₗ m` and `c₂ ⊙ₗ n`. -/
theorem balancing_comparison_action {c : HComposite M N cC cD Q} {c' : HComposite M' N' cC cD Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (he : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g))
    (hl : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e m n).hom) =
        (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj
                  (c₁ ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (c₁ : C₁.carrier) (m : M.carrier) (a : A₂.carrier) (c₂ : C₂.carrier) (n : N.carrier) :
    H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
          (e (c₁ ⊙ₗ m) (a ⊙ₗ (c₂ ⊙ₗ n))).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj (c₁ ⊙ₗ m))).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 (c₂ ⊙ₗ n)) =
        (e ((c₁ ⊙ₗ m) ⊙ᵣ a) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor (c₁ ⊙ₗ m) (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj (c₁ ⊙ₗ m)) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n))).hom := by
  have hX := PrTensorLemmas.map_across F.toHom.toBimoduleFunctor c₁ (C₁.right.obj a).1
    (D₁.right.obj a).1 m (F.centering_comm (𝟙_ A₁.carrier, a) m)
  have hY := δₗ_associativity_inv G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 c₂ n
  have key := PrTensorLemmas.middle_square e he hX
    (Y := (αₗ (C₂.left.obj a).1 c₂ n).inv)
    (Y' := (αₗ (C₂.left.obj a).1 c₂ (G.toHom.toBimoduleFunctor.toFunctor.obj n)).inv)
    (γ₃ := δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 (c₂ ⊙ₗ n) ≫
      ((C₂.left.obj a).1 ⊴ₗ δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n))
    (hY.symm.trans (Category.assoc _ _ _).symm)
    (PrTensorLemmas.isIso_across c₁ (C₁.right.obj a).1 (D₁.right.obj a).1 m
      (M.centering (𝟙_ A₁.carrier, a) m))
    (Iso.isIso_inv _)
    (Iso.isIso_hom (c'.leftIso c₁ (a ⊙ₗ c₂) (F.toHom.toBimoduleFunctor.toFunctor.obj m)
      (G.toHom.toBimoduleFunctor.toFunctor.obj n)))
    (c.leftIso_balancing c₁ a c₂ m n)
    (c'.leftIso_balancing c₁ a c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
      (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (PrTensorLemmas.map_act _ _) (hl _ _ _ _) (hl _ _ _ _)
  have hB := c'.functor.balancing_naturality (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m) (𝟙 a)
    (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n)
  rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at hB
  exact PrTensorLemmas.cancel_square (inferInstanceAs (IsIso
    (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)))
    (MonoidalLeftAction.isIso_actionHomRight (C₂.left.obj a).1
      (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n)) hB key

/-- **The balancings follow from the actions**: isomorphisms that compare `H` with `F` and `G` on
the objects `m ⊠ n` of two horizontal composites, naturally and compatibly with the left lineators,
take the balancing of the first composite to that of the second. -/
theorem balancing_comparison {c : HComposite M N cC cD Q} {c' : HComposite M' N' cC cD Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (he : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g))
    (hl : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e m n).hom) =
        (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj
                  (c₁ ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (m : M.carrier) (a : A₂.carrier) (n : N.carrier) :
    H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom := by
  have hB := c.functor.balancing_naturality (λₗ[C₁.carrier] m).inv (𝟙 a) (λₗ[C₂.carrier] n).inv
  have hB' := c'.functor.balancing_naturality
    (F.toHom.toBimoduleFunctor.toFunctor.map (λₗ[C₁.carrier] m).inv) (𝟙 a)
    (G.toHom.toBimoduleFunctor.toFunctor.map (λₗ[C₂.carrier] n).inv)
  rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at hB hB'
  exact PrTensorLemmas.natural_square e he inferInstance
    (MonoidalLeftAction.isIso_actionHomRight (C₂.left.obj a).1 _) hB hB'
    (δᵣ_naturality_left F.toHom.toBimoduleFunctor.toFunctor (λₗ[C₁.carrier] m).inv
      (D₁.right.obj a).1)
    (δₗ_naturality_right G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1
      (λₗ[C₂.carrier] n).inv)
    (balancing_comparison_action e he hl (𝟙_ C₁.carrier) m a (𝟙_ C₂.carrier) n)

/-- The condition on the balancings in the definition of an induced functor follows from the other
three. -/
theorem isHInducedFunctor_iff_of_actions (c : HComposite M N cC cD Q)
    (c' : HComposite M' N' cC cD Q') (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    IsHInducedFunctor c c' F G H ↔
      ∃ e : ∀ (m : M.carrier) (n : N.carrier),
          H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
              (G.toHom.toBimoduleFunctor.toFunctor.obj n),
        (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
          H.toHom.toBimoduleFunctor.toFunctor.map
                ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
              (e m' n').hom =
            (e m n).hom ≫
              (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
                  (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
                (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
                  (G.toHom.toBimoduleFunctor.toFunctor.map g)) ∧
        (∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
          H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
              δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
                  ((c.functor.functor.obj m).obj n) ≫
                ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e m n).hom) =
            (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
              (c'.functor.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
                  (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
                (c'.functor.functor.obj (c₁ ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                    (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
                  (c'.leftIso c₁ c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                    (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
        ∀ (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
          H.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
              δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
                  ((cD.balanced.functor.obj d₁).obj d₂) ≫
                ((e m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
            (e (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
              (c'.functor.functor.map (δᵣ F.toHom.toBimoduleFunctor.toFunctor m d₁)).app
                  (G.toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
                (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                    (δᵣ G.toHom.toBimoduleFunctor.toFunctor n d₂) ≫
                  (c'.rightIso (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                    (G.toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom :=
  ⟨fun ⟨e, h₁, _, h₃, h₄⟩ => ⟨e, h₁, h₃, h₄⟩,
    fun ⟨e, h₁, h₃, h₄⟩ => ⟨e, h₁, balancing_comparison e h₁ h₃, h₃, h₄⟩⟩

end HComposite

end CenteredBimod

end PrTensor

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimod

section HCompositeAction

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃}

variable {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD}

/-- The left action on a horizontal composite is the one induced by the left actions on `M`
and `N`: a cocontinuous linear functor `G` between two horizontal composites of `M` and `N`
that carries one functor `(m, n) ↦ m ⊠ n` to the other, compatibly with the balancings,
commutes up to isomorphism of functors with the left action of every object `c₁ ⊠ c₂`. -/
theorem HComposite.nonempty_leftAction_comp_iso (h : HComposite M N cC cD Q)
    (h' : HComposite M N cC cD Q') {G : Q.carrier ⥤ Q'.carrier} (hG : IsCocontinuousLinear k G)
    (Φ : h.functor.postcomp G hG.isRightExactLinear ≅ h'.functor) (c₁ : C₁.carrier)
    (c₂ : C₂.carrier) :
    Nonempty ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
          ((cC.balanced.functor.obj c₁).obj c₂) ⋙ G ≅
        G ⋙ (MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
          ((cC.balanced.functor.obj c₁).obj c₂)) := by
  have := Q'.toBimodCatB.isLocallyPresentable
  have hA := Q.toBimodCatB.leftAction_bilinear.1 ((cC.balanced.functor.obj c₁).obj c₂)
  have hA' := Q'.toBimodCatB.leftAction_bilinear.1 ((cC.balanced.functor.obj c₁).obj c₂)
  -- the identification `G (m ⊠ n) ≅ m ⊠ n`, natural in `n` and in `m`, and balanced
  let φ : ∀ (m : M.carrier) (n : N.carrier),
      G.obj ((h.functor.functor.obj m).obj n) ≅ (h'.functor.functor.obj m).obj n :=
    fun m n => ((TensorCat.BalancedFunctor.functorIso Φ).app m).app n
  have hφ₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      G.map ((h.functor.functor.obj m).map g) ≫ (φ m n').hom =
        (φ m n).hom ≫ (h'.functor.functor.obj m).map g := fun m n n' g =>
    ((TensorCat.BalancedFunctor.functorIso Φ).hom.app m).naturality g
  have hφ₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      G.map ((h.functor.functor.map f).app n) ≫ (φ m' n).hom =
        (φ m n).hom ≫ (h'.functor.functor.map f).app n := fun {m m'} f n =>
    congrArg (fun t => t.app n) ((TensorCat.BalancedFunctor.functorIso Φ).hom.naturality f)
  have hφb : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      G.map (h.functor.balancing m a n).hom ≫ (φ m (a ⊙ₗ n)).hom =
        (φ (m ⊙ᵣ a) n).hom ≫ (h'.functor.balancing m a n).hom := fun m a n =>
    Φ.hom.comm m a n
  -- naturality of the comparison isomorphisms of a presentation in `n` and in `m`
  have hL₂ : ∀ {Q₀ : CenteredBimod CC DD} (h₀ : HComposite M N cC cD Q₀) (m : M.carrier)
      {n n' : N.carrier} (g : n ⟶ n'),
      (h₀.functor.functor.obj (c₁ ⊙ₗ m)).map (c₂ ⊴ₗ g) ≫ (h₀.leftIso c₁ c₂ m n').hom =
        (h₀.leftIso c₁ c₂ m n).hom ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (h₀.functor.functor.obj m).map g) := by
    intro Q₀ h₀ m n n' g
    have := h₀.leftIso_naturality (𝟙 c₁) (𝟙 c₂) (𝟙 m) g
    simpa using this
  have hL₁ : ∀ {Q₀ : CenteredBimod CC DD} (h₀ : HComposite M N cC cD Q₀) {m m' : M.carrier}
      (f : m ⟶ m') (n : N.carrier),
      (h₀.functor.functor.map (c₁ ⊴ₗ f)).app (c₂ ⊙ₗ n) ≫ (h₀.leftIso c₁ c₂ m' n).hom =
        (h₀.leftIso c₁ c₂ m n).hom ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (h₀.functor.functor.map f).app n) := by
    intro Q₀ h₀ m m' f n
    have := h₀.leftIso_naturality (𝟙 c₁) (𝟙 c₂) f (𝟙 n)
    simpa using this
  -- the comparison `G (X ⊙ₗ (m ⊠ n)) ≅ X ⊙ₗ G (m ⊠ n)` at the objects `m ⊠ n`
  let ψ : ∀ (m : M.carrier) (n : N.carrier),
      G.obj ((cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ (h.functor.functor.obj m).obj n) ≅
        (cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ G.obj ((h.functor.functor.obj m).obj n) :=
    fun m n => G.mapIso (h.leftIso c₁ c₂ m n).symm ≪≫ φ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n) ≪≫
      h'.leftIso c₁ c₂ m n ≪≫
      ((MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂)).mapIso (φ m n).symm
  refine h.isRelativeDeligneKellyProduct.factorization_unique (hA.comp k hG) (hG.comp k hA')
    (TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => ψ m n) ?_) ?_) ?_)
  · intro n n' g
    exact PrTensorLemmas.transport_comparison_square G
      ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      ((MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      (h.leftIso c₁ c₂ m n) (h.leftIso c₁ c₂ m n') (h'.leftIso c₁ c₂ m n)
      (h'.leftIso c₁ c₂ m n') (φ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)) (φ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n')) (φ m n) (φ m n')
      ((h.functor.functor.obj m).map g) ((h.functor.functor.obj (c₁ ⊙ₗ m)).map (c₂ ⊴ₗ g))
      ((h'.functor.functor.obj m).map g) ((h'.functor.functor.obj (c₁ ⊙ₗ m)).map (c₂ ⊴ₗ g))
      (hL₂ h m g) (hφ₂ m g) (hφ₂ (c₁ ⊙ₗ m) (c₂ ⊴ₗ g)) (hL₂ h' m g)
  · intro m m' f
    ext n
    exact PrTensorLemmas.transport_comparison_square G
      ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      ((MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      (h.leftIso c₁ c₂ m n) (h.leftIso c₁ c₂ m' n) (h'.leftIso c₁ c₂ m n)
      (h'.leftIso c₁ c₂ m' n) (φ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)) (φ (c₁ ⊙ₗ m') (c₂ ⊙ₗ n)) (φ m n) (φ m' n)
      ((h.functor.functor.map f).app n) ((h.functor.functor.map (c₁ ⊴ₗ f)).app (c₂ ⊙ₗ n))
      ((h'.functor.functor.map f).app n) ((h'.functor.functor.map (c₁ ⊴ₗ f)).app (c₂ ⊙ₗ n))
      (hL₁ h f n) (hφ₁ f n) (hφ₁ (c₁ ⊴ₗ f) (c₂ ⊙ₗ n)) (hL₁ h' f n)
  · intro m a n
    exact PrTensorLemmas.transport_comparison_square_of_three G
      ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      ((MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
        ((cC.balanced.functor.obj c₁).obj c₂))
      (h.leftIso c₁ c₂ (m ⊙ᵣ a) n) (h.leftIso c₁ c₂ m (a ⊙ₗ n)) (h'.leftIso c₁ c₂ (m ⊙ᵣ a) n)
      (h'.leftIso c₁ c₂ m (a ⊙ₗ n)) (φ (c₁ ⊙ₗ (m ⊙ᵣ a)) (c₂ ⊙ₗ n))
      (φ ((c₁ ⊙ₗ m) ⊙ᵣ a) (c₂ ⊙ₗ n)).hom (φ (c₁ ⊙ₗ m) (a ⊙ₗ (c₂ ⊙ₗ n))).hom
      (φ (c₁ ⊙ₗ m) (c₂ ⊙ₗ (a ⊙ₗ n))) (φ (m ⊙ᵣ a) n) (φ m (a ⊙ₗ n)) _ _ _ _ _ _ _ _
      (h.balancing_leftIso c₁ c₂ m a n) (hφb m a n) (hφ₁ _ _) (hφb (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n))
      (hφ₂ (c₁ ⊙ₗ m) _) (h'.balancing_leftIso c₁ c₂ m a n)

/-- The right action on a horizontal composite is the one induced by the right actions on
`M` and `N`: a cocontinuous linear functor `G` between two horizontal composites of `M` and
`N` that carries one functor `(m, n) ↦ m ⊠ n` to the other, compatibly with the balancings,
commutes up to isomorphism of functors with the right action of every object `d₁ ⊠ d₂`. -/
theorem HComposite.nonempty_rightAction_comp_iso (h : HComposite M N cC cD Q)
    (h' : HComposite M N cC cD Q') {G : Q.carrier ⥤ Q'.carrier} (hG : IsCocontinuousLinear k G)
    (Φ : h.functor.postcomp G hG.isRightExactLinear ≅ h'.functor) (d₁ : D₁.carrier)
    (d₂ : D₂.carrier) :
    Nonempty ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
          ((cD.balanced.functor.obj d₁).obj d₂) ⋙ G ≅
        G ⋙ (MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
          ((cD.balanced.functor.obj d₁).obj d₂)) := by
  have := Q'.toBimodCatB.isLocallyPresentable
  have hA := Q.toBimodCatB.rightAction_bilinear.1 ((cD.balanced.functor.obj d₁).obj d₂)
  have hA' := Q'.toBimodCatB.rightAction_bilinear.1 ((cD.balanced.functor.obj d₁).obj d₂)
  -- the identification `G (m ⊠ n) ≅ m ⊠ n`, natural in `n` and in `m`, and balanced
  let φ : ∀ (m : M.carrier) (n : N.carrier),
      G.obj ((h.functor.functor.obj m).obj n) ≅ (h'.functor.functor.obj m).obj n :=
    fun m n => ((TensorCat.BalancedFunctor.functorIso Φ).app m).app n
  have hφ₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      G.map ((h.functor.functor.obj m).map g) ≫ (φ m n').hom =
        (φ m n).hom ≫ (h'.functor.functor.obj m).map g := fun m n n' g =>
    ((TensorCat.BalancedFunctor.functorIso Φ).hom.app m).naturality g
  have hφ₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      G.map ((h.functor.functor.map f).app n) ≫ (φ m' n).hom =
        (φ m n).hom ≫ (h'.functor.functor.map f).app n := fun {m m'} f n =>
    congrArg (fun t => t.app n) ((TensorCat.BalancedFunctor.functorIso Φ).hom.naturality f)
  have hφb : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      G.map (h.functor.balancing m a n).hom ≫ (φ m (a ⊙ₗ n)).hom =
        (φ (m ⊙ᵣ a) n).hom ≫ (h'.functor.balancing m a n).hom := fun m a n =>
    Φ.hom.comm m a n
  -- naturality of the comparison isomorphisms of a presentation in `n` and in `m`
  have hR₂ : ∀ {Q₀ : CenteredBimod CC DD} (h₀ : HComposite M N cC cD Q₀) (m : M.carrier)
      {n n' : N.carrier} (g : n ⟶ n'),
      (h₀.functor.functor.obj (m ⊙ᵣ d₁)).map (g ⊵ᵣ d₂) ≫ (h₀.rightIso m n' d₁ d₂).hom =
        (h₀.rightIso m n d₁ d₂).hom ≫
          ((h₀.functor.functor.obj m).map g ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) := by
    intro Q₀ h₀ m n n' g
    have := h₀.rightIso_naturality (𝟙 m) g (𝟙 d₁) (𝟙 d₂)
    simpa using this
  have hR₁ : ∀ {Q₀ : CenteredBimod CC DD} (h₀ : HComposite M N cC cD Q₀) {m m' : M.carrier}
      (f : m ⟶ m') (n : N.carrier),
      (h₀.functor.functor.map (f ⊵ᵣ d₁)).app (n ⊙ᵣ d₂) ≫ (h₀.rightIso m' n d₁ d₂).hom =
        (h₀.rightIso m n d₁ d₂).hom ≫
          ((h₀.functor.functor.map f).app n ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) := by
    intro Q₀ h₀ m m' f n
    have := h₀.rightIso_naturality f (𝟙 n) (𝟙 d₁) (𝟙 d₂)
    simpa using this
  -- the comparison `G ((m ⊠ n) ⊙ᵣ Y) ≅ G (m ⊠ n) ⊙ᵣ Y` at the objects `m ⊠ n`
  let ψ : ∀ (m : M.carrier) (n : N.carrier),
      G.obj ((h.functor.functor.obj m).obj n ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≅
        G.obj ((h.functor.functor.obj m).obj n) ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂ :=
    fun m n => G.mapIso (h.rightIso m n d₁ d₂).symm ≪≫ φ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂) ≪≫
      h'.rightIso m n d₁ d₂ ≪≫
      ((MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂)).mapIso (φ m n).symm
  refine h.isRelativeDeligneKellyProduct.factorization_unique (hA.comp k hG) (hG.comp k hA')
    (TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => ψ m n) ?_) ?_) ?_)
  · intro n n' g
    exact PrTensorLemmas.transport_comparison_square G
      ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      ((MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      (h.rightIso m n d₁ d₂) (h.rightIso m n' d₁ d₂) (h'.rightIso m n d₁ d₂)
      (h'.rightIso m n' d₁ d₂) (φ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)) (φ (m ⊙ᵣ d₁) (n' ⊙ᵣ d₂)) (φ m n) (φ m n')
      ((h.functor.functor.obj m).map g) ((h.functor.functor.obj (m ⊙ᵣ d₁)).map (g ⊵ᵣ d₂))
      ((h'.functor.functor.obj m).map g) ((h'.functor.functor.obj (m ⊙ᵣ d₁)).map (g ⊵ᵣ d₂))
      (hR₂ h m g) (hφ₂ m g) (hφ₂ (m ⊙ᵣ d₁) (g ⊵ᵣ d₂)) (hR₂ h' m g)
  · intro m m' f
    ext n
    exact PrTensorLemmas.transport_comparison_square G
      ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      ((MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      (h.rightIso m n d₁ d₂) (h.rightIso m' n d₁ d₂) (h'.rightIso m n d₁ d₂)
      (h'.rightIso m' n d₁ d₂) (φ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)) (φ (m' ⊙ᵣ d₁) (n ⊙ᵣ d₂)) (φ m n) (φ m' n)
      ((h.functor.functor.map f).app n) ((h.functor.functor.map (f ⊵ᵣ d₁)).app (n ⊙ᵣ d₂))
      ((h'.functor.functor.map f).app n) ((h'.functor.functor.map (f ⊵ᵣ d₁)).app (n ⊙ᵣ d₂))
      (hR₁ h f n) (hφ₁ f n) (hφ₁ (f ⊵ᵣ d₁) (n ⊙ᵣ d₂)) (hR₁ h' f n)
  · intro m a n
    exact PrTensorLemmas.transport_comparison_square_of_three G
      ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      ((MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
        ((cD.balanced.functor.obj d₁).obj d₂))
      (h.rightIso (m ⊙ᵣ a) n d₁ d₂) (h.rightIso m (a ⊙ₗ n) d₁ d₂) (h'.rightIso (m ⊙ᵣ a) n d₁ d₂)
      (h'.rightIso m (a ⊙ₗ n) d₁ d₂) (φ ((m ⊙ᵣ a) ⊙ᵣ d₁) (n ⊙ᵣ d₂))
      (φ ((m ⊙ᵣ d₁) ⊙ᵣ a) (n ⊙ᵣ d₂)).hom (φ (m ⊙ᵣ d₁) (a ⊙ₗ (n ⊙ᵣ d₂))).hom
      (φ (m ⊙ᵣ d₁) ((a ⊙ₗ n) ⊙ᵣ d₂)) (φ (m ⊙ᵣ a) n) (φ m (a ⊙ₗ n)) _ _ _ _ _ _ _ _
      (h.balancing_rightIso m a n d₁ d₂) (hφb m a n) (hφ₁ _ _) (hφb (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂))
      (hφ₂ (m ⊙ᵣ d₁) _) (h'.balancing_rightIso m a n d₁ d₂)

/-- The horizontal composite is unique together with its left action: two presentations of
horizontal composites of `M` and `N` differ by a cocontinuous linear equivalence that carries
one functor `(m, n) ↦ m ⊠ n` to the other, compatibly with the balancings, and commutes up to
isomorphism of functors with the left action of every object `c₁ ⊠ c₂`. -/
theorem HComposite.exists_equivalence_leftAction (h : HComposite M N cC cD Q)
    (h' : HComposite M N cC cD Q') :
    ∃ (e : Q.carrier ≌ Q'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (h.functor.postcomp e.functor he.isRightExactLinear ≅ h'.functor) ∧
      ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier),
        Nonempty ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).obj
              ((cC.balanced.functor.obj c₁).obj c₂) ⋙ e.functor ≅
            e.functor ⋙ (MonoidalLeftAction.curriedAction CC.carrier Q'.carrier).obj
              ((cC.balanced.functor.obj c₁).obj c₂)) := by
  obtain ⟨e, he, ⟨Φ⟩⟩ := h.exists_equivalence h'
  exact ⟨e, he, ⟨Φ⟩, fun c₁ c₂ => h.nonempty_leftAction_comp_iso h' he Φ c₁ c₂⟩

/-- The horizontal composite is unique together with its right action: two presentations of
horizontal composites of `M` and `N` differ by a cocontinuous linear equivalence that carries
one functor `(m, n) ↦ m ⊠ n` to the other, compatibly with the balancings, and commutes up to
isomorphism of functors with the right action of every object `d₁ ⊠ d₂`. -/
theorem HComposite.exists_equivalence_rightAction (h : HComposite M N cC cD Q)
    (h' : HComposite M N cC cD Q') :
    ∃ (e : Q.carrier ≌ Q'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (h.functor.postcomp e.functor he.isRightExactLinear ≅ h'.functor) ∧
      ∀ (d₁ : D₁.carrier) (d₂ : D₂.carrier),
        Nonempty ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).obj
              ((cD.balanced.functor.obj d₁).obj d₂) ⋙ e.functor ≅
            e.functor ⋙ (MonoidalRightAction.curriedAction DD.carrier Q'.carrier).obj
              ((cD.balanced.functor.obj d₁).obj d₂)) := by
  obtain ⟨e, he, ⟨Φ⟩⟩ := h.exists_equivalence h'
  exact ⟨e, he, ⟨Φ⟩, fun d₁ d₂ => h.nonempty_rightAction_comp_iso h' he Φ d₁ d₂⟩

/-- The action of `c₁ ⊠ c₂` on `m ⊠ n` given by actions of `c₁` on `m` and of `c₂` on `n`. -/
noncomputable def HComposite.leftProduct (h : HComposite M N cC cD Q) {c₁ : C₁.carrier}
    {c₂ : C₂.carrier} {m : M.carrier} {n : N.carrier} (a₁ : c₁ ⊙ₗ m ⟶ m) (a₂ : c₂ ⊙ₗ n ⟶ n) :
    (cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ (h.functor.functor.obj m).obj n ⟶
      (h.functor.functor.obj m).obj n :=
  (h.leftIso c₁ c₂ m n).inv ≫ ProductAction.bimap h.functor.functor a₁ a₂

/-- The right action of `d₁ ⊠ d₂` on `m ⊠ n` given by right actions of `d₁` on `m` and of `d₂` on
`n`. -/
noncomputable def HComposite.rightProduct (h : HComposite M N cC cD Q) {d₁ : D₁.carrier}
    {d₂ : D₂.carrier} {m : M.carrier} {n : N.carrier} (b₁ : m ⊙ᵣ d₁ ⟶ m) (b₂ : n ⊙ᵣ d₂ ⟶ n) :
    (h.functor.functor.obj m).obj n ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂ ⟶
      (h.functor.functor.obj m).obj n :=
  (h.rightIso m n d₁ d₂).inv ≫ ProductAction.bimap h.functor.functor b₁ b₂

/-- The product of a module over an algebra in `C₁` and one over an algebra in `C₂` is a module over
the product of the algebras. -/
theorem HComposite.leftProduct_module (h : HComposite M N cC cD Q) {c₁ : C₁.carrier}
    {c₂ : C₂.carrier} {m : M.carrier} {n : N.carrier} {p₁ : c₁ ⊗ c₁ ⟶ c₁} {p₂ : c₂ ⊗ c₂ ⟶ c₂}
    {e₁ : 𝟙_ C₁.carrier ⟶ c₁} {e₂ : 𝟙_ C₂.carrier ⟶ c₂} {a₁ : c₁ ⊙ₗ m ⟶ m} {a₂ : c₂ ⊙ₗ n ⟶ n}
    (h₁ : (p₁ ⊵ₗ m) ≫ a₁ = (αₗ c₁ c₁ m).hom ≫ (c₁ ⊴ₗ a₁) ≫ a₁)
    (h₂ : (p₂ ⊵ₗ n) ≫ a₂ = (αₗ c₂ c₂ n).hom ≫ (c₂ ⊴ₗ a₂) ≫ a₂)
    (u₁ : (e₁ ⊵ₗ m) ≫ a₁ = (λₗ m).hom) (u₂ : (e₂ ⊵ₗ n) ≫ a₂ = (λₗ n).hom) :
    ((μ (Functor.uncurry.obj cC.balanced.functor) (c₁, c₂) (c₁, c₂) ≫
        ProductAction.bimap cC.balanced.functor p₁ p₂) ⊵ₗ (h.functor.functor.obj m).obj n) ≫
          h.leftProduct a₁ a₂ =
        (αₗ _ _ _).hom ≫ (_ ⊴ₗ h.leftProduct a₁ a₂) ≫ h.leftProduct a₁ a₂ ∧
      ((ε (Functor.uncurry.obj cC.balanced.functor) ≫
        ProductAction.bimap cC.balanced.functor e₁ e₂) ⊵ₗ (h.functor.functor.obj m).obj n) ≫
          h.leftProduct a₁ a₂ = (λₗ _).hom :=
  ⟨ProductAction.assoc_of_assoc cC.balanced.functor h.functor.functor h.leftIso
      (fun f₁ f₂ g g' => (Category.assoc _ _ _).trans (h.leftIso_naturality f₁ f₂ g g'))
      ((Category.assoc _ _ _).trans (h.leftIso_associativity c₁ c₁ c₂ c₂ m n)) h₁ h₂,
    ProductAction.unit_of_unit cC.balanced.functor h.functor.functor h.leftIso
      (fun f₁ f₂ g g' => (Category.assoc _ _ _).trans (h.leftIso_naturality f₁ f₂ g g'))
      (h.leftIso_unitality m n) u₁ u₂⟩

/-- The product of right modules over algebras in `D₁` and `D₂` is a right module over the product
of the algebras. -/
theorem HComposite.rightProduct_module (h : HComposite M N cC cD Q) {d₁ : D₁.carrier}
    {d₂ : D₂.carrier} {m : M.carrier} {n : N.carrier} {p₁ : d₁ ⊗ d₁ ⟶ d₁} {p₂ : d₂ ⊗ d₂ ⟶ d₂}
    {e₁ : 𝟙_ D₁.carrier ⟶ d₁} {e₂ : 𝟙_ D₂.carrier ⟶ d₂} {b₁ : m ⊙ᵣ d₁ ⟶ m} {b₂ : n ⊙ᵣ d₂ ⟶ n}
    (h₁ : (m ⊴ᵣ p₁) ≫ b₁ = (αᵣ m d₁ d₁).hom ≫ (b₁ ⊵ᵣ d₁) ≫ b₁)
    (h₂ : (n ⊴ᵣ p₂) ≫ b₂ = (αᵣ n d₂ d₂).hom ≫ (b₂ ⊵ᵣ d₂) ≫ b₂)
    (u₁ : (m ⊴ᵣ e₁) ≫ b₁ = (ρᵣ m).hom) (u₂ : (n ⊴ᵣ e₂) ≫ b₂ = (ρᵣ n).hom) :
    ((h.functor.functor.obj m).obj n ⊴ᵣ
        (μ (Functor.uncurry.obj cD.balanced.functor) (d₁, d₂) (d₁, d₂) ≫
          ProductAction.bimap cD.balanced.functor p₁ p₂)) ≫ h.rightProduct b₁ b₂ =
        (αᵣ _ _ _).hom ≫ (h.rightProduct b₁ b₂ ⊵ᵣ _) ≫ h.rightProduct b₁ b₂ ∧
      ((h.functor.functor.obj m).obj n ⊴ᵣ (ε (Functor.uncurry.obj cD.balanced.functor) ≫
        ProductAction.bimap cD.balanced.functor e₁ e₂)) ≫ h.rightProduct b₁ b₂ = (ρᵣ _).hom :=
  ⟨ProductAction.right_assoc_of_assoc cD.balanced.functor h.functor.functor h.rightIso
      (fun g g' f₁ f₂ => (Category.assoc _ _ _).trans (h.rightIso_naturality g g' f₁ f₂))
      ((Category.assoc _ _ _).trans (h.rightIso_associativity m n d₁ d₁ d₂ d₂)) h₁ h₂,
    ProductAction.right_unit_of_unit cD.balanced.functor h.functor.functor h.rightIso
      (fun g g' f₁ f₂ => (Category.assoc _ _ _).trans (h.rightIso_naturality g g' f₁ f₂))
      (h.rightIso_unitality m n) u₁ u₂⟩

/-- The product of a bimodule over algebras in `C₁` and `D₁` and one over algebras in `C₂` and `D₂`
is a bimodule: its two actions commute. -/
theorem HComposite.product_commute (h : HComposite M N cC cD Q) {c₁ : C₁.carrier} {c₂ : C₂.carrier}
    {m : M.carrier} {n : N.carrier} {d₁ : D₁.carrier} {d₂ : D₂.carrier} {a₁ : c₁ ⊙ₗ m ⟶ m}
    {a₂ : c₂ ⊙ₗ n ⟶ n} {b₁ : m ⊙ᵣ d₁ ⟶ m} {b₂ : n ⊙ᵣ d₂ ⟶ n}
    (h₁ : (a₁ ⊵ᵣ d₁) ≫ b₁ =
      (TensorCat.BimoduleCategory.middleAssocIso c₁ m d₁).hom ≫ (c₁ ⊴ₗ b₁) ≫ a₁)
    (h₂ : (a₂ ⊵ᵣ d₂) ≫ b₂ =
      (TensorCat.BimoduleCategory.middleAssocIso c₂ n d₂).hom ≫ (c₂ ⊴ₗ b₂) ≫ a₂) :
    (h.leftProduct a₁ a₂ ⊵ᵣ _) ≫ h.rightProduct b₁ b₂ =
      (TensorCat.BimoduleCategory.middleAssocIso _ _ _).hom ≫ (_ ⊴ₗ h.rightProduct b₁ b₂) ≫
        h.leftProduct a₁ a₂ :=
  ProductAction.commute_of_middle cC.balanced.functor cD.balanced.functor h.functor.functor
    h.leftIso h.rightIso
    (fun f₁ f₂ g g' => (Category.assoc _ _ _).trans (h.leftIso_naturality f₁ f₂ g g'))
    (fun g g' f₁ f₂ => (Category.assoc _ _ _).trans (h.rightIso_naturality g g' f₁ f₂))
    ((Category.assoc _ _ _).trans (h.middle c₁ c₂ m n d₁ d₂)) h₁ h₂

/-- An object `a` of the middle category that acts beside `c₁` can be moved to `n` in two ways, by
the balancing of `c₁ ⊠ c₂` past `c₂` and past `m` by the balancing of `m ⊠ n`; both agree. -/
theorem HComposite.left_move_eq (h : HComposite M N cC cD Q) (c₁ : C₁.carrier) (a : A₂.carrier)
    (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier) :
    (h.leftIso (c₁ ⊙ᵣ a) c₂ m n).inv ≫
        (h.functor.functor.map ((αₗ c₁ (C₁.right.obj a).1 m).hom ≫
          (c₁ ⊴ₗ (M.centering (𝟙_ A₁.carrier, a) m).hom))).app (c₂ ⊙ₗ n) ≫
            (h.leftIso c₁ c₂ (m ⊙ᵣ a) n).hom ≫
              ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (h.functor.balancing m a n).hom) =
      ((cC.balanced.balancing c₁ a c₂).hom ⊵ₗ (h.functor.functor.obj m).obj n) ≫
        (h.leftIso c₁ (a ⊙ₗ c₂) m n).inv ≫
          (h.functor.functor.obj (c₁ ⊙ₗ m)).map ((((C₂.left.obj a).2.β c₂).hom ⊵ₗ n) ≫
            (αₗ c₂ (C₂.left.obj a).1 n).hom) ≫ (h.leftIso c₁ c₂ m (a ⊙ₗ n)).hom :=
  ProductAction.move_eq (h.leftIso_balancing c₁ a c₂ m n) (h.balancing_leftIso c₁ c₂ m a n)
    (ProductAction.map_comp_app h.functor.functor _ _ _ _)
    ((h.functor.functor.obj (c₁ ⊙ₗ m)).map_comp _ _).symm

/-- An object `a` of the middle category that acts on `m` can be moved to `d₂` in two ways, past `d₁`
and then by the balancing of `d₁ ⊠ d₂`, or by the balancing of `m ⊠ n` and then past `n`; both
agree. -/
theorem HComposite.right_move_eq (h : HComposite M N cC cD Q) (m : M.carrier) (a : A₂.carrier)
    (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier) :
    (h.rightIso (m ⊙ᵣ a) n d₁ d₂).inv ≫
        (h.functor.functor.map ((αᵣ m (D₁.right.obj a).1 d₁).inv ≫
          (m ⊴ᵣ ((D₁.right.obj a).2.β d₁).hom))).app (n ⊙ᵣ d₂) ≫
            (h.rightIso m n (d₁ ⊙ᵣ a) d₂).hom ≫
              ((h.functor.functor.obj m).obj n ⊴ᵣ (cD.balanced.balancing d₁ a d₂).hom) =
      ((h.functor.balancing m a n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
        (h.rightIso m (a ⊙ₗ n) d₁ d₂).inv ≫
          (h.functor.functor.obj (m ⊙ᵣ d₁)).map
              (((N.centering (a, 𝟙_ A₃.bop.carrier) n).hom ⊵ᵣ d₂) ≫
                (αᵣ n (D₂.left.obj a).1 d₂).inv) ≫ (h.rightIso m n d₁ (a ⊙ₗ d₂)).hom :=
  ProductAction.move_eq (h.balancing_rightIso m a n d₁ d₂) (h.rightIso_balancing m n d₁ a d₂)
    (ProductAction.map_comp_app h.functor.functor _ _ _ _)
    ((h.functor.functor.obj (m ⊙ᵣ d₁)).map_comp _ _).symm

end HCompositeAction

end CenteredBimod

end PrTensor
