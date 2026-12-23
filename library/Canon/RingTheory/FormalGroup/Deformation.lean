import Canon.RingTheory.FormalGroup.Height
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Noetherian.Defs

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace FormalGroup

/-- The category `FG`: an object is a pair `(k, Γ)` of a perfect field `k` of characteristic `p`
and a formal group law `Γ` over `k` of height `n`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §2, unnumbered.
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
structure FG (p n : ℕ) [Fact p.Prime] where
  /-- The perfect field `k`. -/
  k : Type u
  [field : Field k]
  [perfectField : PerfectField k]
  [charP : CharP k p]
  /-- The formal group law `Γ` over `k`. -/
  Γ : FGL k
  /-- `Γ` has height `n`. -/
  hasHeight : Γ.toFormalGroup.HasHeight p n

attribute [instance] FG.field FG.perfectField FG.charP

variable {p n : ℕ} [Fact p.Prime]

/-- A morphism `α = (i, f) : (k₁, Γ₁) → (k₂, Γ₂)` of `FG`: a ring map `i : k₂ → k₁` (note the
direction) and an isomorphism `f : Γ₁ → i^*Γ₂` of formal group laws over `k₁`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §2, unnumbered.
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
@[ext]
structure FG.Hom (X Y : FG.{u} p n) where
  /-- The ring map `i : k₂ → k₁`. -/
  ringHom : Y.k →+* X.k
  /-- The isomorphism `f : Γ₁ → i^*Γ₂` in `fgl(k₁)`. -/
  iso : X.Γ ⟶ (FGL.baseChange ringHom).obj Y.Γ

/-- The category structure on `FG`: `𝟙 = (id, id)` and `(i, f) ≫ (j, g) = (i ∘ j, i^*g ∘ f)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §2, unnumbered.
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
instance FG.instCategory : Category (FG.{u} p n) where
  Hom := FG.Hom
  id X := ⟨RingHom.id X.k, 𝟙 X.Γ⟩
  comp f g := ⟨f.ringHom.comp g.ringHom, f.iso ≫ (FGL.baseChange f.ringHom).map g.iso⟩
  id_comp := fun (f : FG.Hom _ _) ↦ FG.Hom.ext rfl <| heq_of_eq <| (Category.id_comp _).trans <|
    FormalGroup.Iso.ext (congrFun PowerSeries.map_id _) (congrFun PowerSeries.map_id _)
  comp_id := fun {_ Y} (f : FG.Hom _ _) ↦ FG.Hom.ext rfl <| heq_of_eq <| by
    change f.iso ≫ (FGL.baseChange f.ringHom).map (𝟙 Y.Γ) = f.iso
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  assoc := fun (f : FG.Hom _ _) (g : FG.Hom _ _) (h : FG.Hom _ _) ↦ FG.Hom.ext rfl <|
    heq_of_eq <| by
      change (f.iso ≫ (FGL.baseChange f.ringHom).map g.iso) ≫
          (FGL.baseChange (f.ringHom.comp g.ringHom)).map h.iso =
        f.iso ≫ (FGL.baseChange f.ringHom).map (g.iso ≫ (FGL.baseChange g.ringHom).map h.iso)
      rw [CategoryTheory.Functor.map_comp]
      exact Category.assoc _ _ _

/-- A deformation of a formal group law `Γ₀` over a field `κ` along `ρ : A → κ`, where `A` is a
complete local Noetherian ring and `ρ` induces `A/m_A ≅ κ`: a pair `(Ĝ, α)` of a formal group
law `Ĝ` over `A` and an isomorphism `α : Γ₀ ≅ ρ^*Ĝ`. Such pairs form the category
`Def_{Γ₀}(A, ρ)`, the comma category `Γ₀ ↓ ρ^*`; a morphism `(Ĝ, α) → (Ĝ', α')` is an
isomorphism `g : Ĝ → Ĝ'` with `ρ^*g ∘ α = α'`.
See more: Lurie, Elliptic Cohomology II, §3, unnumbered (introductory paragraph preceding
Theorem 3.0.1).
Catalogue: ht-def-deformation-of-a-formal-group-3. -/
abbrev DeformationAlong {κ : Type u} [Field κ] (Γ₀ : FGL κ) {A : Type v} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (ρ : A →+* κ)
    [Fact (Function.Surjective ρ)] : Type _ :=
  StructuredArrow Γ₀ (FGL.baseChange ρ)

/-- An object of `Def_Γ(B)`: a deformation `(G, i)` of `(k, Γ)` to a complete local ring `B`
(maximal ideal `m`, projection `π : B → B/m`), i.e. a formal group law `G` over `B` and a ring
map `i : k → B/m` such that `i^*Γ = π^*G`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.1-4.2, unnumbered.
Catalogue: ht-def-deformation-category-of-a-formal-group. -/
structure Def {k : Type u} [Field k] (Γ : FGL k) (B : Type v) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] where
  /-- The formal group law `G` over `B`. -/
  G : FGL B
  /-- The ring map `i : k → B/m`. -/
  i : k →+* ResidueField B
  /-- `i^*Γ = π^*G`. -/
  reduction : (FGL.baseChange i).obj Γ = (FGL.baseChange (residue B)).obj G

variable {k : Type u} [Field k] {Γ : FGL k} {B : Type v} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- A morphism of deformations `(G₁, i₁) → (G₂, i₂)`. It exists only when `i₁ = i₂`, and is then
a `⋆`-isomorphism: an isomorphism `f : G₁ → G₂` of formal group laws over `B` with
`f(x) ≡ x mod m_B`, i.e. `π_* f` is the identity of `π^*G₁ = π^*G₂`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.1, unnumbered.
Catalogue: ht-def-morphism-of-deformations-star-isomorphism. -/
@[ext]
structure Def.StarIso (X Y : Def Γ B) where
  /-- The isomorphism `f : G₁ → G₂` in `fgl(B)`. -/
  iso : X.G ⟶ Y.G
  /-- `i₁ = i₂`. -/
  i_eq : X.i = Y.i
  /-- `f(x) ≡ x mod m_B`. -/
  map_residue : PowerSeries.map (residue B) (FormalGroup.Iso.hom iso) = PowerSeries.X

/-- The groupoid `Def_Γ(B)`: objects the deformations of `(k, Γ)` to `B`, morphisms the
`⋆`-isomorphisms, composed as isomorphisms in `fgl(B)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.1-4.2, unnumbered.
Catalogue: ht-def-deformation-category-of-a-formal-group. -/
instance Def.instGroupoid : Groupoid (Def Γ B) where
  Hom := Def.StarIso
  id X := ⟨𝟙 X.G, rfl, PowerSeries.map_X _⟩
  comp := fun (f : Def.StarIso _ _) (g : Def.StarIso _ _) ↦ ⟨f.iso ≫ g.iso, f.i_eq.trans g.i_eq,
    (PowerSeries.map_subst (h := residue B) (PowerSeries.HasSubst.of_constantCoeff_zero'
      (FormalGroup.Iso.constantCoeff_hom f.iso)) (FormalGroup.Iso.hom g.iso)).trans <| by
        change (PowerSeries.map (residue B) (FormalGroup.Iso.hom g.iso)).subst
          (PowerSeries.map (residue B) (FormalGroup.Iso.hom f.iso)) = _
        rw [f.map_residue, PowerSeries.X_subst, g.map_residue]⟩
  id_comp := fun (f : Def.StarIso _ _) ↦ Def.StarIso.ext (Category.id_comp f.iso)
  comp_id := fun (f : Def.StarIso _ _) ↦ Def.StarIso.ext (Category.comp_id f.iso)
  assoc := fun (f : Def.StarIso _ _) (g : Def.StarIso _ _) (h : Def.StarIso _ _) ↦
    Def.StarIso.ext (Category.assoc f.iso g.iso h.iso)
  inv := fun (f : Def.StarIso _ _) ↦ ⟨Groupoid.inv f.iso, f.i_eq.symm, by
    change PowerSeries.map (residue B) (FormalGroup.Iso.inv f.iso) = _
    calc PowerSeries.map (residue B) (FormalGroup.Iso.inv f.iso)
        = (PowerSeries.map (residue B) (FormalGroup.Iso.inv f.iso)).subst
            (PowerSeries.map (residue B) (FormalGroup.Iso.hom f.iso)) := by
          rw [f.map_residue, PowerSeries.X_subst]
      _ = PowerSeries.map (residue B) ((FormalGroup.Iso.inv f.iso).subst
            (FormalGroup.Iso.hom f.iso)) :=
          (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
            (FormalGroup.Iso.constantCoeff_hom f.iso)) _).symm
      _ = PowerSeries.X := by
          rw [FormalGroup.Iso.inv_subst_hom, PowerSeries.map_X]⟩
  inv_comp := fun (f : Def.StarIso _ _) ↦ Def.StarIso.ext (Groupoid.inv_comp f.iso)
  comp_inv := fun (f : Def.StarIso _ _) ↦ Def.StarIso.ext (Groupoid.comp_inv f.iso)

variable (Γ B) in
/-- The fibre `Def_Γ(B)_j` over a ring map `j : k → B/m`: the full subgroupoid of `Def_Γ(B)` on
the deformations `(G, i)` with `i = j`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-def-fiber-def-b-j-of-the-deformation-category-over-a-fixed-map-i. -/
abbrev Def.Fiber (j : k →+* ResidueField B) : Type _ :=
  ObjectProperty.FullSubcategory fun X : Def Γ B ↦ X.i = j

/-- `Def_Γ(B)_j` is a groupoid, a full subgroupoid of `Def_Γ(B)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-def-fiber-def-b-j-of-the-deformation-category-over-a-fixed-map-i. -/
instance Def.Fiber.instGroupoid (j : k →+* ResidueField B) : Groupoid (Def.Fiber Γ B j) :=
  InducedCategory.groupoid (Def Γ B) ObjectProperty.FullSubcategory.obj

end FormalGroup
