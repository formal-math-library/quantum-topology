import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Unoriented
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of unoriented bordisms

Closed manifolds and equivalence classes of bordisms form a symmetric monoidal category under
disjoint union.

## Main definitions

* `Canon.UnorientedBord d`, with `UnorientedBord.homMk W` and `UnorientedBord.ofDiffeomorph φ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon

/-- Equivalence of bordisms, as a setoid. -/
instance UnorientedBordism.setoid {d : ℕ} (X Y : ClosedManifold d) : Setoid
    (UnorientedBordism X Y) :=
  ⟨UnorientedBordism.IsEquivalent, ⟨UnorientedBordism.IsEquivalent.refl,
      UnorientedBordism.IsEquivalent.symm,
    UnorientedBordism.IsEquivalent.trans⟩⟩

section
variable {d : ℕ} {X Y Z X' Y' : ClosedManifold d}

theorem UnorientedBordism.comp_equiv ⦃W W' : UnorientedBordism X Y⦄
    (h : W ≈ W') ⦃V V' : UnorientedBordism Y Z⦄ (h' : V ≈ V') :
    W.comp V ≈ W'.comp V' :=
  UnorientedBordism.comp_congr h h'

theorem UnorientedBordism.sum_equiv ⦃W W' : UnorientedBordism X Y⦄
    (h : W ≈ W') ⦃V V' : UnorientedBordism X' Y'⦄ (h' : V ≈ V') :
    W.sum V ≈ W'.sum V' :=
  UnorientedBordism.sum_congr h h'

end

/-- The objects of the category `nCob` of unoriented bordisms, `n = d + 1`: closed `d`-manifolds.
The category is `UnorientedBord.category`, symmetric monoidal under disjoint union by
`UnorientedBord.monoidalCategory` and `UnorientedBord.symmetricCategory`.


-/
structure UnorientedBord (d : ℕ) : Type 1 where
  /-- The underlying closed manifold. -/
  manifold : ClosedManifold d

namespace UnorientedBord

open CategoryTheory MonoidalCategory

variable {d : ℕ}

instance instCategoryStruct : CategoryStruct (UnorientedBord d) where
  Hom X Y := Quotient (UnorientedBordism.setoid X.manifold Y.manifold)
  id X := ⟦UnorientedBordism.cylinder (Diffeomorph.refl _ _ _)⟧
  comp f g := Quotient.map₂ UnorientedBordism.comp UnorientedBordism.comp_equiv f g

/-- The morphism that a bordism represents: its class up to equivalence.

-/
def homMk {X Y : UnorientedBord d} (W : UnorientedBordism X.manifold Y.manifold) : X ⟶ Y := ⟦W⟧

theorem homMk_surjective {X Y : UnorientedBord d} : Function.Surjective (homMk (X := X) (Y := Y)) :=
  Quotient.mk_surjective

theorem homMk_eq_iff {X Y : UnorientedBord d} {W W' : UnorientedBordism X.manifold Y.manifold} :
    homMk W = homMk W' ↔ UnorientedBordism.IsEquivalent W W' :=
  Quotient.eq

theorem homMk_sound {X Y : UnorientedBord d} {W W' : UnorientedBordism X.manifold Y.manifold}
    (h : UnorientedBordism.IsEquivalent W W') : homMk W = homMk W' :=
  Quotient.sound h

theorem homMk_comp {X Y Z : UnorientedBord d} (W : UnorientedBordism X.manifold Y.manifold)
    (W' : UnorientedBordism Y.manifold Z.manifold) : homMk W ≫ homMk W' = homMk (W.comp W') :=
  rfl

theorem id_comp_hom {X Y : UnorientedBord d} (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  refine ((homMk_sound (UnorientedBordism.cylinder_comp _ W)).symm).trans ?_
  exact homMk_sound ⟨Diffeomorph.refl _ _ _,
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩

theorem comp_id_hom {X Y : UnorientedBord d} (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  refine ((homMk_sound (UnorientedBordism.comp_cylinder W _)).symm).trans ?_
  exact homMk_sound ⟨Diffeomorph.refl _ _ _,
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩

theorem assoc_hom {X Y Z U : UnorientedBord d} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ U) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  obtain ⟨W₁, rfl⟩ := homMk_surjective f
  obtain ⟨W₂, rfl⟩ := homMk_surjective g
  obtain ⟨W₃, rfl⟩ := homMk_surjective h
  exact homMk_sound (UnorientedBordism.comp_assoc W₁ W₂ W₃)

/-- The category of unoriented bordisms: morphisms are classes of bordisms, composed by gluing,
with the cylinders as identities.

-/
instance category : Category (UnorientedBord d) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom

/-- The morphism given by the mapping cylinder of a diffeomorphism.

-/
def ofDiffeomorph {X Y : UnorientedBord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) : X ⟶ Y :=
  homMk (UnorientedBordism.cylinder φ)

theorem ofDiffeomorph_congr {X Y : UnorientedBord d}
    {φ φ' : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier}
    (h : ∀ x, φ x = φ' x) : ofDiffeomorph φ = ofDiffeomorph φ' := by
  obtain rfl : φ = φ' := Diffeomorph.ext h
  rfl

theorem ofDiffeomorph_eq_id {X : UnorientedBord d}
    {φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.manifold.carrier} (h : ∀ x, φ x = x) :
    ofDiffeomorph φ = 𝟙 X :=
  ofDiffeomorph_congr (φ' := Diffeomorph.refl _ _ _) h

theorem ofDiffeomorph_comp {X Y Z : UnorientedBord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier)
    (ψ : Y.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.manifold.carrier) :
    ofDiffeomorph φ ≫ ofDiffeomorph ψ =
      ofDiffeomorph (φ.trans ψ)  :=
  ((homMk_sound (UnorientedBordism.cylinder_comp φ (UnorientedBordism.cylinder ψ))).symm).trans
    (homMk_sound (UnorientedBordism.precomp_cylinder φ ψ)).symm

/-- The isomorphism given by a diffeomorphism. -/
def isoOfDiffeomorph {X Y : UnorientedBord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) : X ≅ Y where
  hom := ofDiffeomorph φ
  inv := ofDiffeomorph φ.symm
  hom_inv_id := by rw [ofDiffeomorph_comp]; exact ofDiffeomorph_eq_id φ.symm_apply_apply
  inv_hom_id := by rw [ofDiffeomorph_comp]; exact ofDiffeomorph_eq_id φ.apply_symm_apply

theorem homMk_comp_ofDiffeomorph {X Y Z : UnorientedBord d}
    (W : UnorientedBordism X.manifold Y.manifold)
    (φ : Y.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.manifold.carrier) :
    homMk W ≫ ofDiffeomorph φ = homMk (W.postcomp φ) :=
  (homMk_sound (UnorientedBordism.comp_cylinder W φ)).symm

theorem ofDiffeomorph_comp_homMk {X Y Z : UnorientedBord d}
    (W : UnorientedBordism Y.manifold Z.manifold)
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) :
    ofDiffeomorph φ ≫ homMk W = homMk (W.precomp φ) :=
  (homMk_sound (UnorientedBordism.cylinder_comp φ W)).symm

/-- The disjoint union of two morphisms. -/
def sumHom {X Y X' Y' : UnorientedBord d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ({ manifold := X.manifold.disjointUnion X'.manifold } : UnorientedBord d) ⟶
      { manifold := Y.manifold.disjointUnion Y'.manifold } :=
  Quotient.map₂ UnorientedBordism.sum UnorientedBordism.sum_equiv f g

theorem sumHom_ofDiffeomorph {X Y X' Y' : UnorientedBord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier)
    (ψ : X'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.manifold.carrier) :
    sumHom (ofDiffeomorph φ) (ofDiffeomorph ψ) =
      ofDiffeomorph (φ.sumCongr ψ) :=
  (homMk_sound (UnorientedBordism.cylinder_sum φ ψ)).symm

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (UnorientedBord d) where
  tensorObj X Y := { manifold := X.manifold.disjointUnion Y.manifold }
  tensorHom f g := sumHom f g
  whiskerLeft X _ _ g := sumHom (𝟙 X) g
  whiskerRight f Y := sumHom f (𝟙 Y)
  tensorUnit := { manifold := ClosedManifold.empty d }
  associator X Y Z := isoOfDiffeomorph (Diffeomorph.sumAssoc (𝓡 d) _ ∞ _ _)
  leftUnitor X := isoOfDiffeomorph
    ((Diffeomorph.sumComm (𝓡 d) (ClosedManifold.empty d).carrier ∞ _).trans
      (Diffeomorph.sumEmpty (𝓡 d) X.manifold.carrier ∞))
  rightUnitor X := isoOfDiffeomorph (Diffeomorph.sumEmpty (𝓡 d) X.manifold.carrier ∞)

/-- The identity cylinder of the empty manifold, the unit for disjoint union of bordisms. -/
abbrev emptyCylinder (d : ℕ) :
    UnorientedBordism (ClosedManifold.empty d) (ClosedManifold.empty d) :=
  UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) (ClosedManifold.empty d).carrier ∞)

instance : IsEmpty (emptyCylinder d).carrier :=
  inferInstanceAs (IsEmpty ((ClosedManifold.empty d).carrier × Icc (0 : ℝ) 1))

theorem id_tensorHom_id_hom (X Y : UnorientedBord d) : (𝟙 X) ⊗ₘ (𝟙 Y) = 𝟙 (X ⊗ Y) :=
  (sumHom_ofDiffeomorph _ _).trans (ofDiffeomorph_eq_id fun x ↦ by cases x <;> rfl)

theorem tensorHom_comp_tensorHom_hom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : UnorientedBord d} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f₁
  obtain ⟨W', rfl⟩ := homMk_surjective f₂
  obtain ⟨V, rfl⟩ := homMk_surjective g₁
  obtain ⟨V', rfl⟩ := homMk_surjective g₂
  exact (homMk_sound (UnorientedBordism.sum_comp_sum W V W' V')).symm

theorem associator_naturality_hom {X₁ X₂ X₃ Y₁ Y₂ Y₃ : UnorientedBord d} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  obtain ⟨g, rfl⟩ := homMk_surjective f₂
  obtain ⟨h, rfl⟩ := homMk_surjective f₃
  exact (homMk_comp_ofDiffeomorph _ _).trans
    ((homMk_sound (UnorientedBordism.sum_assoc f g h)).trans (ofDiffeomorph_comp_homMk _ _).symm)

theorem leftUnitor_naturality_hom {X Y : UnorientedBord d} (f₁ : X ⟶ Y) :
    (𝟙 (𝟙_ (UnorientedBord d)) ⊗ₘ f₁) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f₁ := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  exact (homMk_comp_ofDiffeomorph _ _).trans
    ((homMk_sound (UnorientedBordism.sum_left_empty (emptyCylinder d) f)).trans
      (ofDiffeomorph_comp_homMk _ _).symm)

theorem rightUnitor_naturality_hom {X Y : UnorientedBord d} (f₁ : X ⟶ Y) :
    (f₁ ⊗ₘ 𝟙 (𝟙_ (UnorientedBord d))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f₁ := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  exact (homMk_comp_ofDiffeomorph _ _).trans
    ((homMk_sound (UnorientedBordism.sum_right_empty (emptyCylinder d) f)).trans
      (ofDiffeomorph_comp_homMk _ _).symm)

theorem pentagon_hom (W X Y Z : UnorientedBord d) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  change sumHom (ofDiffeomorph _) (ofDiffeomorph _) ≫ ofDiffeomorph _ ≫
    sumHom (ofDiffeomorph _) (ofDiffeomorph _) = ofDiffeomorph _ ≫ ofDiffeomorph _
  refine (congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _)
    ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _)).trans
      (ofDiffeomorph_comp _ _))).trans ?_
  refine (ofDiffeomorph_comp _ _).trans ?_
  refine Eq.trans ?_ (ofDiffeomorph_comp _ _).symm
  exact ofDiffeomorph_congr fun x ↦ by rcases x with ((x | x) | x) | x <;> rfl

theorem triangle_hom (X Y : UnorientedBord d) :
    (α_ X (𝟙_ (UnorientedBord d)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  change ofDiffeomorph _ ≫ sumHom (ofDiffeomorph _) (ofDiffeomorph _) =
    sumHom (ofDiffeomorph _) (ofDiffeomorph _)
  refine ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _)).trans
    (ofDiffeomorph_comp _ _)).trans ?_
  refine Eq.trans ?_ (sumHom_ofDiffeomorph _ _).symm
  exact ofDiffeomorph_congr fun x ↦ by
    rcases x with (x | x) | x
    · rfl
    · exact isEmptyElim (α := (ClosedManifold.empty d).carrier) x
    · rfl

/-- Disjoint union makes unoriented bordisms a monoidal category, with unit the empty manifold.

-/
instance monoidalCategory : MonoidalCategory (UnorientedBord d) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := id_tensorHom_id_hom)
  (id_tensorHom := fun _ _ _ _ ↦ rfl)
  (tensorHom_id := fun _ _ ↦ rfl)
  (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom_hom)
  (associator_naturality := associator_naturality_hom)
  (leftUnitor_naturality := leftUnitor_naturality_hom)
  (rightUnitor_naturality := rightUnitor_naturality_hom)
  (pentagon := pentagon_hom)
  (triangle := triangle_hom)

theorem sumHom_naturality {X Y X' Y' : UnorientedBord d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    sumHom f g ≫ ofDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _) =
      ofDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _) ≫ sumHom g f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  exact (homMk_comp_ofDiffeomorph _ _).trans
    ((homMk_sound (UnorientedBordism.sum_swap f g)).trans (ofDiffeomorph_comp_homMk _ _).symm)

/-- The exchange `X ⊔ Y → Y ⊔ X` as an isomorphism. -/
def braidingIso (X Y : UnorientedBord d) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _)

theorem braidingIso_naturality_right (X : UnorientedBord d) {Y Z : UnorientedBord d} (f : Y ⟶ Z) :
    (X ◁ f) ≫ (braidingIso X Z).hom = (braidingIso X Y).hom ≫ (f ▷ X) :=
  sumHom_naturality (𝟙 X) f

theorem braidingIso_naturality_left {X Y : UnorientedBord d} (f : X ⟶ Y) (Z : UnorientedBord d) :
    (f ▷ Z) ≫ (braidingIso Y Z).hom = (braidingIso X Z).hom ≫ (Z ◁ f) :=
  sumHom_naturality f (𝟙 Z)

theorem braidingIso_hexagon_forward (X Y Z : UnorientedBord d) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) := by
  change ofDiffeomorph _ ≫ ofDiffeomorph _ ≫ ofDiffeomorph _ =
    sumHom (ofDiffeomorph _) (ofDiffeomorph _) ≫ ofDiffeomorph _ ≫
      sumHom (ofDiffeomorph _) (ofDiffeomorph _)
  refine ((congrArg (CategoryStruct.comp _) (ofDiffeomorph_comp _ _)).trans
    (ofDiffeomorph_comp _ _)).trans (Eq.trans ?_
      ((congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _)
        ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _)).trans
          (ofDiffeomorph_comp _ _))).trans (ofDiffeomorph_comp _ _)).symm)
  exact ofDiffeomorph_congr fun x ↦ by rcases x with (x | x) | x <;> rfl

theorem braidingIso_hexagon_reverse (X Y Z : UnorientedBord d) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) := by
  change ofDiffeomorph _ ≫ ofDiffeomorph _ ≫ ofDiffeomorph _ =
    sumHom (ofDiffeomorph _) (ofDiffeomorph _) ≫ ofDiffeomorph _ ≫
      sumHom (ofDiffeomorph _) (ofDiffeomorph _)
  refine ((congrArg (CategoryStruct.comp _) (ofDiffeomorph_comp _ _)).trans
    (ofDiffeomorph_comp _ _)).trans (Eq.trans ?_
      ((congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _)
        ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _)).trans
          (ofDiffeomorph_comp _ _))).trans (ofDiffeomorph_comp _ _)).symm)
  exact ofDiffeomorph_congr fun x ↦ by rcases x with x | (x | x) <;> rfl

theorem braidingIso_symmetry (X Y : UnorientedBord d) :
    (braidingIso X Y).hom ≫ (braidingIso Y X).hom = 𝟙 (X ⊗ Y) := by
  refine (ofDiffeomorph_comp _ _).trans (ofDiffeomorph_eq_id fun x ↦ ?_)
  cases x <;> rfl

/-- The braiding of unoriented bordisms exchanges the summands, by a cylinder; it is symmetric.

-/
instance symmetricCategory : SymmetricCategory (UnorientedBord d) where
  braiding := braidingIso
  braiding_naturality_right := braidingIso_naturality_right
  braiding_naturality_left := braidingIso_naturality_left
  hexagon_forward := braidingIso_hexagon_forward
  hexagon_reverse := braidingIso_hexagon_reverse
  symmetry := braidingIso_symmetry

end UnorientedBord

end Canon
