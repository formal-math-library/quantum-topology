import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The bordism category

Closed oriented manifolds and equivalence classes of bordisms form a symmetric monoidal category
under disjoint union.

## Main definitions

* `Canon.Bord d`, with `Bord.homMk W` and `Bord.ofDiffeomorph φ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon

/-- Equivalence of bordisms, as a setoid. -/
instance Bordism.setoid {d : ℕ} (X Y : ClosedOrientedManifold d) : Setoid (Bordism X Y) :=
  ⟨Bordism.IsEquivalent, ⟨Bordism.IsEquivalent.refl, Bordism.IsEquivalent.symm,
    Bordism.IsEquivalent.trans⟩⟩

section
variable {d : ℕ} {X Y Z X' Y' : ClosedOrientedManifold d}

theorem Bordism.comp_equiv ⦃W W' : Bordism X Y⦄ (h : W ≈ W') ⦃V V' : Bordism Y Z⦄ (h' : V ≈ V') :
    W.comp V ≈ W'.comp V' :=
  Bordism.comp_congr h h'

theorem Bordism.sum_equiv ⦃W W' : Bordism X Y⦄ (h : W ≈ W') ⦃V V' : Bordism X' Y'⦄ (h' : V ≈ V') :
    W.sum V ≈ W'.sum V' :=
  Bordism.sum_congr h h'

theorem IsOrientationPreserving.trans_diffeomorph {φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    {ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier}
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    IsOrientationPreserving X.orientation Z.orientation (φ.trans ψ) :=
  hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp))

end

/-- The objects of the category of oriented bordisms in dimension `d + 1`: closed oriented
`d`-manifolds. The category is `Bord.category`; it is symmetric monoidal by
`Bord.monoidalCategory` and `Bord.symmetricCategory`.

-/
structure Bord (d : ℕ) : Type 1 where
  /-- The underlying closed oriented manifold. -/
  manifold : ClosedOrientedManifold d

namespace Bord

open CategoryTheory MonoidalCategory

variable {d : ℕ}

/-- The category of oriented bordisms: a morphism is an equivalence class of bordisms, the
composite is got by gluing along the common boundary and the identity is the cylinder.

-/
instance category : Category (Bord d) where
  Hom X Y := Quotient (Bordism.setoid X.manifold Y.manifold)
  id X := ⟦Bordism.cylinder (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)⟧
  comp f g := Quotient.map₂ Bordism.comp Bordism.comp_equiv f g
  id_comp f := by
    induction f using Quotient.inductionOn with | h W => ?_
    refine ((Quotient.sound (Bordism.cylinder_comp _ _ W)).symm).trans ?_
    exact Quotient.sound ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  comp_id f := by
    induction f using Quotient.inductionOn with | h W => ?_
    refine ((Quotient.sound (Bordism.comp_cylinder W _ _)).symm).trans ?_
    exact Quotient.sound ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  assoc f g h := by
    induction f using Quotient.inductionOn with | h W₁ => ?_
    induction g using Quotient.inductionOn with | h W₂ => ?_
    induction h using Quotient.inductionOn with | h W₃ => ?_
    exact Quotient.sound (Bordism.comp_assoc W₁ W₂ W₃)

/-- The morphism of `Bord d` that a bordism represents: its class up to equivalence.

-/
def homMk {X Y : Bord d} (W : Bordism X.manifold Y.manifold) : X ⟶ Y := ⟦W⟧

theorem homMk_surjective {X Y : Bord d} : Function.Surjective (homMk (X := X) (Y := Y)) :=
  Quotient.mk_surjective

theorem homMk_eq_iff {X Y : Bord d} {W W' : Bordism X.manifold Y.manifold} :
    homMk W = homMk W' ↔ Bordism.IsEquivalent W W' :=
  Quotient.eq

theorem homMk_sound {X Y : Bord d} {W W' : Bordism X.manifold Y.manifold}
    (h : Bordism.IsEquivalent W W') : homMk W = homMk W' :=
  Quotient.sound h

theorem homMk_comp {X Y Z : Bord d} (W : Bordism X.manifold Y.manifold)
    (W' : Bordism Y.manifold Z.manifold) : homMk W ≫ homMk W' = homMk (W.comp W') :=
  rfl

/-- The morphism given by the cylinder of an orientation-preserving diffeomorphism `φ`: the class
of `X × [0, 1]` with `x` at `0` and `φ x` at `1` as boundary parametrisations.

-/
def ofDiffeomorph {X Y : Bord d} (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier)
    (hφ : IsOrientationPreserving X.manifold.orientation Y.manifold.orientation φ) : X ⟶ Y :=
  homMk (Bordism.cylinder φ hφ)

theorem ofDiffeomorph_congr {X Y : Bord d}
    {φ φ' : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier} {hφ hφ'}
    (h : ∀ x, φ x = φ' x) : ofDiffeomorph φ hφ = ofDiffeomorph φ' hφ' := by
  obtain rfl : φ = φ' := Diffeomorph.ext h
  rfl

theorem ofDiffeomorph_eq_id {X : Bord d}
    {φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.manifold.carrier} {hφ} (h : ∀ x, φ x = x) :
    ofDiffeomorph φ hφ = 𝟙 X :=
  ofDiffeomorph_congr (φ' := Diffeomorph.refl _ _ _) (hφ' := isOrientationPreserving_id _) h

theorem ofDiffeomorph_comp {X Y Z : Bord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) (hφ)
    (ψ : Y.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.manifold.carrier) (hψ) :
    ofDiffeomorph φ hφ ≫ ofDiffeomorph ψ hψ =
      ofDiffeomorph (φ.trans ψ) (IsOrientationPreserving.trans_diffeomorph hφ hψ) :=
  ((homMk_sound (Bordism.cylinder_comp φ hφ (Bordism.cylinder ψ hψ))).symm).trans
    (homMk_sound (Bordism.precomp_cylinder φ hφ ψ hψ _)).symm

/-- The isomorphism given by an orientation-preserving diffeomorphism. -/
def isoOfDiffeomorph {X Y : Bord d} (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier)
    (hφ : IsOrientationPreserving X.manifold.orientation Y.manifold.orientation φ) : X ≅ Y where
  hom := ofDiffeomorph φ hφ
  inv := ofDiffeomorph φ.symm hφ.symm_diffeomorph
  hom_inv_id := by rw [ofDiffeomorph_comp]; exact ofDiffeomorph_eq_id φ.symm_apply_apply
  inv_hom_id := by rw [ofDiffeomorph_comp]; exact ofDiffeomorph_eq_id φ.apply_symm_apply

theorem homMk_comp_ofDiffeomorph {X Y Z : Bord d} (W : Bordism X.manifold Y.manifold)
    (φ : Y.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.manifold.carrier) (hφ) :
    homMk W ≫ ofDiffeomorph φ hφ = homMk (W.postcomp φ hφ) :=
  (homMk_sound (Bordism.comp_cylinder W φ hφ)).symm

theorem ofDiffeomorph_comp_homMk {X Y Z : Bord d} (W : Bordism Y.manifold Z.manifold)
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) (hφ) :
    ofDiffeomorph φ hφ ≫ homMk W = homMk (W.precomp φ hφ) :=
  (homMk_sound (Bordism.cylinder_comp φ hφ W)).symm

/-- The disjoint union of two morphisms. -/
def sumHom {X Y X' Y' : Bord d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ({ manifold := X.manifold.disjointUnion X'.manifold } : Bord d) ⟶
      { manifold := Y.manifold.disjointUnion Y'.manifold } :=
  Quotient.map₂ Bordism.sum Bordism.sum_equiv f g

theorem sumHom_ofDiffeomorph {X Y X' Y' : Bord d}
    (φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier) (hφ)
    (ψ : X'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.manifold.carrier) (hψ) :
    sumHom (ofDiffeomorph φ hφ) (ofDiffeomorph ψ hψ) =
      ofDiffeomorph (φ.sumCongr ψ)
        (hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))) :=
  (homMk_sound (Bordism.cylinder_sum φ hφ ψ hψ _)).symm

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Bord d) where
  tensorObj X Y := { manifold := X.manifold.disjointUnion Y.manifold }
  tensorHom f g := sumHom f g
  whiskerLeft X _ _ g := sumHom (𝟙 X) g
  whiskerRight f Y := sumHom f (𝟙 Y)
  tensorUnit := { manifold := ClosedOrientedManifold.empty d }
  associator X Y Z := isoOfDiffeomorph (Diffeomorph.sumAssoc (𝓡 d) _ ∞ _ _)
    (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))
  leftUnitor X := isoOfDiffeomorph
    ((Diffeomorph.sumComm (𝓡 d) (ClosedOrientedManifold.empty d).carrier ∞ _).trans
      (Diffeomorph.sumEmpty (𝓡 d) X.manifold.carrier ∞))
    (IsOrientationPreserving.trans_diffeomorph
      (X := (ClosedOrientedManifold.empty d).disjointUnion X.manifold)
      (Y := X.manifold.disjointUnion (ClosedOrientedManifold.empty d)) (Z := X.manifold)
      (isOrientationPreserving_sumComm _ _ (n := ∞))
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))
  rightUnitor X := isoOfDiffeomorph (Diffeomorph.sumEmpty (𝓡 d) X.manifold.carrier ∞)
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))

/-- The identity cylinder of the empty manifold, the unit for disjoint union of bordisms. -/
abbrev emptyCylinder (d : ℕ) :
    Bordism (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d) :=
  Bordism.cylinder (Diffeomorph.refl (𝓡 d) (ClosedOrientedManifold.empty d).carrier ∞)
    (isOrientationPreserving_id (ClosedOrientedManifold.empty d).orientation)

instance : IsEmpty (emptyCylinder d).carrier :=
  inferInstanceAs (IsEmpty ((ClosedOrientedManifold.empty d).carrier × Icc (0 : ℝ) 1))

theorem id_tensorHom_id_hom (X Y : Bord d) : (𝟙 X) ⊗ₘ (𝟙 Y) = 𝟙 (X ⊗ Y) :=
  (sumHom_ofDiffeomorph _ _ _ _).trans (ofDiffeomorph_eq_id fun x ↦ by cases x <;> rfl)

theorem tensorHom_comp_tensorHom_hom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Bord d} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f₁
  obtain ⟨W', rfl⟩ := homMk_surjective f₂
  obtain ⟨V, rfl⟩ := homMk_surjective g₁
  obtain ⟨V', rfl⟩ := homMk_surjective g₂
  exact (homMk_sound (Bordism.sum_comp_sum W V W' V')).symm

theorem associator_naturality_hom {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Bord d} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  obtain ⟨g, rfl⟩ := homMk_surjective f₂
  obtain ⟨h, rfl⟩ := homMk_surjective f₃
  exact (homMk_comp_ofDiffeomorph _ _ _).trans
    ((homMk_sound (Bordism.sum_assoc f g h _ _)).trans (ofDiffeomorph_comp_homMk _ _ _).symm)

theorem leftUnitor_naturality_hom {X Y : Bord d} (f₁ : X ⟶ Y) :
    (𝟙 (𝟙_ (Bord d)) ⊗ₘ f₁) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f₁ := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  exact (homMk_comp_ofDiffeomorph _ _ _).trans
    ((homMk_sound (Bordism.sum_left_empty (emptyCylinder d) f _ _)).trans
      (ofDiffeomorph_comp_homMk _ _ _).symm)

theorem rightUnitor_naturality_hom {X Y : Bord d} (f₁ : X ⟶ Y) :
    (f₁ ⊗ₘ 𝟙 (𝟙_ (Bord d))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f₁ := by
  obtain ⟨f, rfl⟩ := homMk_surjective f₁
  exact (homMk_comp_ofDiffeomorph _ _ _).trans
    ((homMk_sound (Bordism.sum_right_empty (emptyCylinder d) f _ _)).trans
      (ofDiffeomorph_comp_homMk _ _ _).symm)

theorem pentagon_hom (W X Y Z : Bord d) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  change sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _) ≫ ofDiffeomorph _ _ ≫
    sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _) = ofDiffeomorph _ _ ≫ ofDiffeomorph _ _
  refine (congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _ _ _)
    ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _ _ _)).trans
      (ofDiffeomorph_comp _ _ _ _))).trans ?_
  refine (ofDiffeomorph_comp _ _ _ _).trans ?_
  refine Eq.trans ?_ (ofDiffeomorph_comp _ _ _ _).symm
  exact ofDiffeomorph_congr fun x ↦ by rcases x with ((x | x) | x) | x <;> rfl

theorem triangle_hom (X Y : Bord d) :
    (α_ X (𝟙_ (Bord d)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  change ofDiffeomorph _ _ ≫ sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _) =
    sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _)
  refine ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _ _ _)).trans
    (ofDiffeomorph_comp _ _ _ _)).trans ?_
  refine Eq.trans ?_ (sumHom_ofDiffeomorph _ _ _ _).symm
  exact ofDiffeomorph_congr fun x ↦ by
    rcases x with (x | x) | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty d).carrier) x
    · rfl

/-- Disjoint union as the tensor product of the bordism category, with the empty manifold as
unit. The associator and the unitors are cylinders of the canonical diffeomorphisms.
-/
instance monoidalCategory : MonoidalCategory (Bord d) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := id_tensorHom_id_hom)
  (id_tensorHom := fun _ _ _ _ ↦ rfl)
  (tensorHom_id := fun _ _ ↦ rfl)
  (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom_hom)
  (associator_naturality := associator_naturality_hom)
  (leftUnitor_naturality := leftUnitor_naturality_hom)
  (rightUnitor_naturality := rightUnitor_naturality_hom)
  (pentagon := pentagon_hom)
  (triangle := triangle_hom)

theorem sumHom_naturality {X Y X' Y' : Bord d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    sumHom f g ≫ ofDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _)
        (isOrientationPreserving_sumComm _ _ (n := ∞)) =
      ofDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _)
        (isOrientationPreserving_sumComm _ _ (n := ∞)) ≫ sumHom g f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  exact (homMk_comp_ofDiffeomorph _ _ _).trans
    ((homMk_sound (Bordism.sum_swap f g _ _)).trans (ofDiffeomorph_comp_homMk _ _ _).symm)

/-- The exchange `X ⊔ Y → Y ⊔ X` as an isomorphism. -/
def braidingIso (X Y : Bord d) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfDiffeomorph (Diffeomorph.sumComm (𝓡 d) _ ∞ _)
    (isOrientationPreserving_sumComm _ _ (n := ∞))

theorem braidingIso_naturality_right (X : Bord d) {Y Z : Bord d} (f : Y ⟶ Z) :
    (X ◁ f) ≫ (braidingIso X Z).hom = (braidingIso X Y).hom ≫ (f ▷ X) :=
  sumHom_naturality (𝟙 X) f

theorem braidingIso_naturality_left {X Y : Bord d} (f : X ⟶ Y) (Z : Bord d) :
    (f ▷ Z) ≫ (braidingIso Y Z).hom = (braidingIso X Z).hom ≫ (Z ◁ f) :=
  sumHom_naturality f (𝟙 Z)

theorem braidingIso_hexagon_forward (X Y Z : Bord d) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) := by
  change ofDiffeomorph _ _ ≫ ofDiffeomorph _ _ ≫ ofDiffeomorph _ _ =
    sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _) ≫ ofDiffeomorph _ _ ≫
      sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _)
  refine ((congrArg (CategoryStruct.comp _) (ofDiffeomorph_comp _ _ _ _)).trans
    (ofDiffeomorph_comp _ _ _ _)).trans (Eq.trans ?_
      ((congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _ _ _)
        ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _ _ _)).trans
          (ofDiffeomorph_comp _ _ _ _))).trans (ofDiffeomorph_comp _ _ _ _)).symm)
  exact ofDiffeomorph_congr fun x ↦ by rcases x with (x | x) | x <;> rfl

theorem braidingIso_hexagon_reverse (X Y Z : Bord d) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) := by
  change ofDiffeomorph _ _ ≫ ofDiffeomorph _ _ ≫ ofDiffeomorph _ _ =
    sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _) ≫ ofDiffeomorph _ _ ≫
      sumHom (ofDiffeomorph _ _) (ofDiffeomorph _ _)
  refine ((congrArg (CategoryStruct.comp _) (ofDiffeomorph_comp _ _ _ _)).trans
    (ofDiffeomorph_comp _ _ _ _)).trans (Eq.trans ?_
      ((congrArg₂ CategoryStruct.comp (sumHom_ofDiffeomorph _ _ _ _)
        ((congrArg (CategoryStruct.comp _) (sumHom_ofDiffeomorph _ _ _ _)).trans
          (ofDiffeomorph_comp _ _ _ _))).trans (ofDiffeomorph_comp _ _ _ _)).symm)
  exact ofDiffeomorph_congr fun x ↦ by rcases x with x | (x | x) <;> rfl

theorem braidingIso_symmetry (X Y : Bord d) :
    (braidingIso X Y).hom ≫ (braidingIso Y X).hom = 𝟙 (X ⊗ Y) := by
  refine (ofDiffeomorph_comp _ _ _ _).trans (ofDiffeomorph_eq_id fun x ↦ ?_)
  cases x <;> rfl

/-- The symmetric braiding of the bordism category: the cylinder of the exchange
`X ⊔ Y → Y ⊔ X`.
-/
instance symmetricCategory : SymmetricCategory (Bord d) where
  braiding := braidingIso
  braiding_naturality_right := braidingIso_naturality_right
  braiding_naturality_left := braidingIso_naturality_left
  hexagon_forward := braidingIso_hexagon_forward
  hexagon_reverse := braidingIso_hexagon_reverse
  symmetry := braidingIso_symmetry

end Bord

end Canon
