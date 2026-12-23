import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Canon.RepresentationTheory.GeometricLanglands.WeakGeometricAction

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory MonoidalOpposite

/-- A weak action of a group `Γ` on a category `C`: a weak homomorphism from `Γ` to the monoidal
category `End(C)` of endo-functors of `C` (with `F ⊗ G = F ∘ G`), assigning to each element of
`Γ` an endo-functor of `C` (see `MonoidalCategory.WeakHom`).
See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, p. 10.
Catalogue: rt-def-weak-action-group-category. -/
abbrev WeakGroupAction (Γ : Type*) [Group Γ] (C : Type u) [Category.{v} C] :=
  MonoidalCategory.WeakHom Γ (Endofunctors C)

namespace WeakGroupAction

variable {Γ : Type*} [Group Γ] {C : Type u} [Category.{v} C]

/-- Two endo-functors have the same class in `End(C)` exactly when they are isomorphic.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem toSkeleton_mop_eq_iff (F G : C ⥤ C) :
    toSkeleton (C := Endofunctors C) (mop F) =
      toSkeleton (C := Endofunctors C) (mop G) ↔ Nonempty (F ≅ G) := by
  refine (toSkeleton_eq_toSkeleton_iff (C := Endofunctors C)).trans ⟨?_, ?_⟩
  · rintro ⟨e⟩
    exact ⟨(unmopFunctor (C ⥤ C)).mapIso e⟩
  · rintro ⟨e⟩
    exact ⟨(mopFunctor (C ⥤ C)).mapIso e⟩

/-- The class of a composite `F ∘ G = G ⋙ F` is the product of the classes of `F` and `G`, in
this order.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem toSkeleton_mop_comp (F G : C ⥤ C) :
    toSkeleton (C := Endofunctors C) (mop (G ⋙ F)) =
      toSkeleton (C := Endofunctors C) (mop F) *
        toSkeleton (C := Endofunctors C) (mop G) :=
  Skeleton.toSkeleton_tensorObj (C := Endofunctors C) (mop F) (mop G)

/-- The class of the identity functor is the unit of the monoid of classes.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem toSkeleton_mop_id :
    toSkeleton (C := Endofunctors C) (mop (𝟭 C)) = 1 :=
  rfl

/-- A chosen endo-functor of `C` in the class `ρ γ` of a weak action `ρ`.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
def functor (ρ : WeakGroupAction Γ C) (γ : Γ) : C ⥤ C :=
  unmop ((fromSkeleton (Endofunctors C)).obj (ρ γ).val)

/-- The chosen functor lies in the class `ρ γ`.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem toSkeleton_functor (ρ : WeakGroupAction Γ C) (γ : Γ) :
    toSkeleton (C := Endofunctors C) (mop (ρ.functor γ)) = (ρ γ).val :=
  toSkeleton_fromSkeleton_obj _

/-- An endo-functor lies in the class `ρ γ` exactly when it is isomorphic to the chosen one.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem nonempty_iso_functor_iff (ρ : WeakGroupAction Γ C) (γ : Γ) (F : C ⥤ C) :
    Nonempty (F ≅ ρ.functor γ) ↔
      toSkeleton (C := Endofunctors C) (mop F) = (ρ γ).val := by
  rw [← toSkeleton_functor ρ γ, toSkeleton_mop_eq_iff]

/-- The unit of `Γ` acts by a functor isomorphic to the identity.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem functor_one (ρ : WeakGroupAction Γ C) : Nonempty (ρ.functor 1 ≅ 𝟭 C) := by
  rw [← toSkeleton_mop_eq_iff, toSkeleton_functor, map_one, toSkeleton_mop_id, Units.val_one]

/-- A product acts by the composite: `ρ(γδ) ≅ ρ(γ) ∘ ρ(δ) = ρ(δ) ⋙ ρ(γ)`.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem functor_mul (ρ : WeakGroupAction Γ C) (γ δ : Γ) :
    Nonempty (ρ.functor (γ * δ) ≅ ρ.functor δ ⋙ ρ.functor γ) := by
  rw [← toSkeleton_mop_eq_iff, toSkeleton_mop_comp, toSkeleton_functor, toSkeleton_functor,
    toSkeleton_functor, map_mul, Units.val_mul]

/-- Each element of `Γ` acts by an auto-equivalence of `C`.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem functor_isEquivalence (ρ : WeakGroupAction Γ C) (γ : Γ) :
    (ρ.functor γ).IsEquivalence := by
  obtain ⟨e₁⟩ := ρ.functor_mul γ⁻¹ γ
  obtain ⟨e₂⟩ := ρ.functor_mul γ γ⁻¹
  obtain ⟨i₁⟩ := ρ.functor_one
  obtain ⟨i₂⟩ := ρ.functor_one
  rw [inv_mul_cancel] at e₁
  rw [mul_inv_cancel] at e₂
  exact (Equivalence.mk (ρ.functor γ) (ρ.functor γ⁻¹) (i₁.symm ≪≫ e₁)
    (e₂.symm ≪≫ i₂)).isEquivalence_functor

/-- The weak action given by endo-functors `F γ` with `F 1 ≅ 𝟭 C` and
`F (γ * δ) ≅ F γ ∘ F δ = F δ ⋙ F γ`; no compatibility of these isomorphisms is asked.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
def ofFunctors (F : Γ → C ⥤ C) (one : Nonempty (F 1 ≅ 𝟭 C))
    (mul : ∀ γ δ, Nonempty (F (γ * δ) ≅ F δ ⋙ F γ)) : WeakGroupAction Γ C :=
  MonoidHom.toHomUnits
    { toFun := fun γ => toSkeleton (C := Endofunctors C) (mop (F γ))
      map_one' := by
        rw [← toSkeleton_mop_id, toSkeleton_mop_eq_iff]
        exact one
      map_mul' := fun γ δ => by
        rw [← toSkeleton_mop_comp, toSkeleton_mop_eq_iff]
        exact mul γ δ }

/-- The weak action built from functors `F γ` acts, up to isomorphism, by `F γ`.

See more: Bezrukavnikov, Mirković, Representations of semi-simple Lie algebras in prime
characteristic and noncommutative Springer resolution, §1.1, unnumbered definition, pdf p. 10.
Catalogue: rt-def-weak-action-group-category. -/
theorem ofFunctors_functor (F : Γ → C ⥤ C) (one : Nonempty (F 1 ≅ 𝟭 C))
    (mul : ∀ γ δ, Nonempty (F (γ * δ) ≅ F δ ⋙ F γ)) (γ : Γ) :
    Nonempty (F γ ≅ (ofFunctors F one mul).functor γ) := by
  rw [nonempty_iso_functor_iff]
  rfl

end WeakGroupAction

end CategoryTheory
