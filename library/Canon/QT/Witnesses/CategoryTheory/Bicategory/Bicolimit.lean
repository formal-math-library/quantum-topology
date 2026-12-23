import Canon.CategoryTheory.Bicategory.Bicolimit
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.Finset.Lattice.Basic

universe v u

open CategoryTheory Bicategory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Bicolimit

section Coproduct

open Lax
open scoped Lax.StrongTrans

variable {P : Type} [SemilatticeSup P]

/-- The pair `a, b` as a diagram of shape the discrete two-object 2-category in the poset `P`
(a locally discrete 2-category): `false ↦ a`, `true ↦ b`. -/
def pairDiagram (a b : P) : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P :=
  (Discrete.functor (fun t : Bool => if t then b else a)).toPseudofunctor.toLax

lemma pairDiagram_obj_le (a b : P) (t : LocallyDiscrete (Discrete Bool)) :
    ((pairDiagram a b).obj t).as ≤ a ⊔ b := by
  rcases t with ⟨⟨_ | _⟩⟩
  · exact le_sup_left
  · exact le_sup_right

/-- Any two parallel 1-morphisms of `LocallyDiscrete P` are equal. -/
lemma hom_eq {x y : LocallyDiscrete P} (f g : x ⟶ y) : f = g := by
  rcases f with ⟨f⟩; rcases g with ⟨g⟩
  exact congrArg _ (Subsingleton.elim f g)

/-- The invertible 2-morphism between two parallel 1-morphisms of `LocallyDiscrete P`. -/
def homIso {x y : LocallyDiscrete P} (f g : x ⟶ y) : f ≅ g := eqToIso (hom_eq f g)

/-- A strong transformation from `pairDiagram a b` to a constant diagram at `y` whose objects
sit above `a` and `b`. -/
def pairCocone (a b : P) (y : LocallyDiscrete P)
    (h : ∀ t, (pairDiagram a b).obj t ⟶ y) :
    StrongTrans (pairDiagram a b) (Lax.const _ y) where
  app t := h t
  naturality _ := homIso _ _
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The modification between any two lax transformations between diagrams in
`LocallyDiscrete P`. -/
def pairMod {F G : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P}
    (η θ : LaxTrans F G) : LaxTrans.Modification η θ where
  app t := (homIso _ _).hom
  naturality := by intros; exact Subsingleton.elim _ _

lemma mod_subsingleton {F G : LocallyDiscrete (Discrete Bool) ⥤ᴸ LocallyDiscrete P}
    {η θ : LaxTrans F G} (Γ Δ : LaxTrans.Modification η θ) : Γ = Δ :=
  LaxTrans.Modification.ext (funext fun _ => Subsingleton.elim _ _)

/-- The binary coproduct (join) `a ⊔ b` in a join-semilattice `P`, viewed as a locally discrete
2-category, is a bicolimit of the pair diagram `a, b`: the apex is `a ⊔ b`, the cocone the two
inclusions `a ≤ a ⊔ b`, `b ≤ a ⊔ b`. -/
def pairBicolimit (a b : P) : Bicategory.Bicolimit (pairDiagram a b) where
  pt := ⟨a ⊔ b⟩
  cocone := pairCocone a b _ fun t => ⟨homOfLE (pairDiagram_obj_le a b t)⟩
  essSurj Y σ := by
    have ha : a ≤ Y.as := (σ.app ⟨⟨false⟩⟩).as.le
    have hb : b ≤ Y.as := (σ.app ⟨⟨true⟩⟩).as.le
    exact ⟨⟨homOfLE (sup_le ha hb)⟩,
      ⟨{ hom := pairMod _ _, inv := pairMod _ _
         hom_inv_id := mod_subsingleton _ _
         inv_hom_id := mod_subsingleton _ _ }⟩⟩
  bijective Y f g := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
    ⟨eqToHom (hom_eq f g), mod_subsingleton _ _⟩⟩

/-- The coproduct `{2} ∪ {3} = {2, 3}` in `Finset ℕ` (a locally discrete 2-category) is a
bicolimit of the two-object discrete diagram `{2}, {3}`. -/
def finsetCoproductBicolimit :
    Bicategory.Bicolimit (pairDiagram ({2} : Finset ℕ) {3}) :=
  pairBicolimit _ _

/-- The apex of `finsetCoproductBicolimit` is `{2, 3}`, neither of the two diagram objects. -/
theorem finsetCoproductBicolimit_pt : finsetCoproductBicolimit.pt.as = {2, 3} := rfl

end Coproduct

section Bar

variable (A : Type u) [Category.{v} A] [MonoidalCategory A]

/-- `G₁ (m, a, b, n) = (m ⊗ a, b, n)`. -/
@[simps]
def barG₁ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1 ⊗ x.2.1, x.2.2.1, x.2.2.2)
  map f := (f.1 ⊗ₘ f.2.1, f.2.2.1, f.2.2.2)

/-- `G₂ (m, a, b, n) = (m, a ⊗ b, n)`. -/
@[simps]
def barG₂ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1, x.2.1 ⊗ x.2.2.1, x.2.2.2)
  map f := (f.1, f.2.1 ⊗ₘ f.2.2.1, f.2.2.2)

/-- `G₃ (m, a, b, n) = (m, a, b ⊗ n)`. -/
@[simps]
def barG₃ : (A × A × A × A) ⥤ (A × A × A) where
  obj x := (x.1, x.2.1, x.2.2.1 ⊗ x.2.2.2)
  map f := (f.1, f.2.1, f.2.2.1 ⊗ₘ f.2.2.2)

/-- `F₁ (m, a, n) = (m ⊗ a, n)`. -/
@[simps]
def barF₁ : (A × A × A) ⥤ (A × A) where
  obj x := (x.1 ⊗ x.2.1, x.2.2)
  map f := (f.1 ⊗ₘ f.2.1, f.2.2)

/-- `F₂ (m, a, n) = (m, a ⊗ n)`. -/
@[simps]
def barF₂ : (A × A × A) ⥤ (A × A) where
  obj x := (x.1, x.2.1 ⊗ x.2.2)
  map f := (f.1, f.2.1 ⊗ₘ f.2.2)

/-- `κ₁ : F₂ ∘ G₁ ⟶ F₁ ∘ G₃`, the identity of `(m ⊗ a, b ⊗ n)`. -/
def barκ₁ : barG₁ A ⋙ barF₂ A ⟶ barG₃ A ⋙ barF₁ A where
  app x := 𝟙 (x.1 ⊗ x.2.1, x.2.2.1 ⊗ x.2.2.2)
  naturality _ _ f := by ext <;> simp [barG₁, barG₃, barF₁, barF₂]

/-- `κ₂ : F₁ ∘ G₁ ⟶ F₁ ∘ G₂`, the associator `((m ⊗ a) ⊗ b, n) ⟶ (m ⊗ (a ⊗ b), n)`. -/
def barκ₂ : barG₁ A ⋙ barF₁ A ⟶ barG₂ A ⋙ barF₁ A where
  app x := ((α_ x.1 x.2.1 x.2.2.1).hom, 𝟙 x.2.2.2)
  naturality _ _ f := by
    ext
    · exact associator_naturality f.1 f.2.1 f.2.2.1
    · simp [barG₁, barG₂, barF₁]

/-- `κ₃ : F₂ ∘ G₃ ⟶ F₂ ∘ G₂`, the inverse associator `(m, a ⊗ (b ⊗ n)) ⟶ (m, (a ⊗ b) ⊗ n)`. -/
def barκ₃ : barG₃ A ⋙ barF₂ A ⟶ barG₂ A ⋙ barF₂ A where
  app x := (𝟙 x.1, (α_ x.2.1 x.2.2.1 x.2.2.2).inv)
  naturality _ _ f := by
    ext
    · simp [barG₂, barG₃, barF₂]
    · exact associator_inv_naturality f.2.1 f.2.2.1 f.2.2.2

/-- The truncated bar diagram `A⁴ ⇉⇉⇉ A³ ⇉ A²` of the regular module `A` over a monoidal
category `A`, as generator data of a diagram of shape `D` in the 2-category `Cat`. -/
def barLaxData : Bicategory.TruncatedBarShape.LaxData Cat.{v, u} where
  xa := Cat.of (A × A × A × A)
  xb := Cat.of (A × A × A)
  xc := Cat.of (A × A)
  g₁ := (barG₁ A).toCatHom
  g₂ := (barG₂ A).toCatHom
  g₃ := (barG₃ A).toCatHom
  f₁ := (barF₁ A).toCatHom
  f₂ := (barF₂ A).toCatHom
  κ₁ := (barκ₁ A).toCatHom₂
  κ₂ := (barκ₂ A).toCatHom₂
  κ₃ := (barκ₃ A).toCatHom₂

/-- The truncated bar construction of the regular module `ModuleCat ℚ` over the monoidal
category `(ModuleCat ℚ, ⊗)` in `Cat`: `G₁ G₂ G₃`, `F₁ F₂` the action functors, `κ₁` the
identity, `κ₂ κ₃` the associators (Cooke, Definition 2.19, with the cartesian product of
categories in place of `⊠`). -/
noncomputable def moduleCatBarLaxData :
    Bicategory.TruncatedBarShape.LaxData Cat.{0, 1} :=
  barLaxData (ModuleCat.{0} ℚ)

end Bar

end QT.Witnesses.CategoryTheory.Bicategory.Bicolimit

