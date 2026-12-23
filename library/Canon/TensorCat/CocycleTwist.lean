/-
Twisting the associativity constraint of a graded linear monoidal category by a 3-cocycle.
-/
import Canon.TensorCat.Graded
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.TensorCat.AssociatorTwist
import Canon.Lemmas.TensorCat.GradedProjection

/-!
# Twisting a graded monoidal category by a 3-cocycle

Let `C` be a `k`-linear monoidal category with bilinear tensor product, graded by a group `G`,
and let `ω` be a 3-cocycle on `G` with values in `kˣ`.

* `TensorCat.Grading.Twist γ ω hω`: the category `C^ω`, as the tuple of its type of objects
  `(γ.Twist ω hω).1` and its structures. Objects, morphisms, tensor product and unit object
  are those of `C`. On homogeneous objects of degrees `a`, `b`, `c` the associativity
  isomorphism is that of `C` multiplied by `ω a b c`, and the left and right unit isomorphisms
  of a homogeneous object of degree `a` are those of `C` multiplied by `(ω 1 1 a)⁻¹` and by
  `ω a 1 1`; for a normalized cocycle the unit isomorphisms are those of `C`.
* `TensorCat.Grading.twistAssociator`, `TensorCat.Grading.twistLeftUnitor`,
  `TensorCat.Grading.twistRightUnitor`: these isomorphisms for arbitrary objects, and
  `TensorCat.Grading.twistMonoidal`: the monoidal structure that they form.
-/

namespace TensorCat

namespace Grading

open CategoryTheory MonoidalCategory groupCohomology

universe w' w v u

variable {k : Type w'} [CommRing k] {G : Type w} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The endomorphism of an object `X` of a graded category that multiplies the part of `X` of
degree `a` by the scalar `u a`: the sum of `u a • γ.proj a X` over the degrees `a` of `X`. -/
noncomputable def scale [DecidableEq G] (γ : Grading G C) (u : G → k) (X : C) : X ⟶ X :=
  ∑ a ∈ γ.degrees X, u a • γ.proj a X

/-- The endomorphism of `(X ⊗ Y) ⊗ Z` that multiplies the tensor product of the parts of `X`,
`Y`, `Z` of degrees `a`, `b`, `c` by the scalar `w a b c`. -/
noncomputable def scale₃ [DecidableEq G] (γ : Grading G C) (w : G → G → G → k) (X Y Z : C) :
    (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  ∑ a ∈ γ.degrees X, ∑ b ∈ γ.degrees Y, ∑ c ∈ γ.degrees Z,
    w a b c • ((γ.proj a X ⊗ₘ γ.proj b Y) ⊗ₘ γ.proj c Z)

/-- The associativity isomorphism of the twist: the associativity isomorphism of `C` after the
automorphism of `(X ⊗ Y) ⊗ Z` that multiplies by `ω a b c` the tensor product of the parts of
`X`, `Y`, `Z` of degrees `a`, `b`, `c`. -/
noncomputable def twistAssociator [DecidableEq G] [MonoidalPreadditive C] [MonoidalLinear k C]
    (γ : Grading G C) (ω : G → G → G → kˣ) (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) where
  hom := γ.scale₃ (fun a b c => (ω a b c : k)) X Y Z ≫ (α_ X Y Z).hom
  inv := (α_ X Y Z).inv ≫ γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) X Y Z
  hom_inv_id := (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ)
    ω X Y Z).hom_inv_id
  inv_hom_id := (Twist.associator γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ)
    ω X Y Z).inv_hom_id

/-- The left unit isomorphism of the twist: the left unit isomorphism of `C` followed by the
automorphism of `X` that multiplies the part of degree `a` by `(ω 1 1 a)⁻¹`. -/
noncomputable def twistLeftUnitor [DecidableEq G] (γ : Grading G C) (ω : G → G → G → kˣ)
    (X : C) : 𝟙_ C ⊗ X ≅ X where
  hom := (λ_ X).hom ≫ γ.scale (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X
  inv := γ.scale (fun a => (ω 1 1 a : k)) X ≫ (λ_ X).inv
  hom_inv_id := (λ_ X ≪≫ (Twist.scaleIso γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) (fun a => ω 1 1 a) X).symm).hom_inv_id
  inv_hom_id := (λ_ X ≪≫ (Twist.scaleIso γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) (fun a => ω 1 1 a) X).symm).inv_hom_id

/-- The right unit isomorphism of the twist: the right unit isomorphism of `C` followed by the
automorphism of `X` that multiplies the part of degree `a` by `ω a 1 1`. -/
noncomputable def twistRightUnitor [DecidableEq G] (γ : Grading G C) (ω : G → G → G → kˣ)
    (X : C) : X ⊗ 𝟙_ C ≅ X where
  hom := (ρ_ X).hom ≫ γ.scale (fun a => (ω a 1 1 : k)) X
  inv := γ.scale (fun a => (((ω a 1 1)⁻¹ : kˣ) : k)) X ≫ (ρ_ X).inv
  hom_inv_id := (ρ_ X ≪≫ Twist.scaleIso γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) (fun a => ω a 1 1) X).hom_inv_id
  inv_hom_id := (ρ_ X ≪≫ Twist.scaleIso γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) (fun a => ω a 1 1) X).inv_hom_id

/-- The scalars of the twisted unit isomorphisms fit the triangle identity: for a 3-cocycle
`ω`, `ω a 1 c * (ω 1 1 c)⁻¹ = ω a 1 1`. -/
theorem twist_triangle_scalar {ω : G → G → G → kˣ} (hω : IsMulCocycle₃B ω) (a c : G) :
    (ω a 1 c : k) * (((ω 1 1 c)⁻¹ : kˣ) : k) = (ω a 1 1 : k) := by
  rw [hω.map_one_mid a c, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- The monoidal structure on `C` with the tensor product and the unit object of `C`, the
associativity isomorphism `twistAssociator` and the unit isomorphisms `twistLeftUnitor` and
`twistRightUnitor`: on the part of `(X ⊗ Y) ⊗ Z` of degrees `a`, `b`, `c` the associativity
isomorphism is `ω a b c` times that of `C`, and on the part of `X` of degree `a` the left and
the right unit isomorphisms are `(ω 1 1 a)⁻¹` and `ω a 1 1` times those of `C`. -/
@[instance_reducible]
noncomputable def twistMonoidal [DecidableEq G] [MonoidalPreadditive C]
    [MonoidalLinear k C] (γ : Grading G C) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) : MonoidalCategory C where
  tensorObj X Y := X ⊗ Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := f ⊗ₘ g
  tensorUnit := 𝟙_ C
  associator X Y Z := γ.twistAssociator ω X Y Z
  leftUnitor X := γ.twistLeftUnitor ω X
  rightUnitor X := γ.twistRightUnitor ω X
  tensorHom_def f g := MonoidalCategory.tensorHom_def f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := MonoidalCategory.tensorHom_comp_tensorHom f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X Y
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X Y
  associator_naturality f₁ f₂ f₃ :=
    Twist.associator_naturality γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) ω f₁ f₂ f₃
  leftUnitor_naturality f :=
    Twist.leftUnitor_naturality γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) _ f
  rightUnitor_naturality f :=
    Twist.rightUnitor_naturality γ.proj γ.degrees (proj_naturality γ) (proj_comp_proj γ)
      (sum_degrees_proj γ) _ f
  pentagon W X Y Z :=
    Twist.pentagon γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω
      (tensorHom_proj_comp_proj γ) hω W X Y Z
  triangle X Y :=
    Twist.triangle γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) ω (proj_one_unit γ)
      _ _ (twist_triangle_scalar hω) X Y

/-- The twist `C^ω` of a `k`-linear monoidal category `C` graded by a group `G`, for a
3-cocycle `ω` on `G` with values in the units of `k`: the category `C` with its morphisms, its
additive and `k`-linear structures, and the monoidal structure `twistMonoidal`. It has the
objects, the morphisms, the tensor product of objects and of morphisms and the unit object of
`C`. Its associativity isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` is that of `C` composed with the
automorphism of `(X ⊗ Y) ⊗ Z` that multiplies by `ω a b c` the tensor product of the parts of
`X`, `Y`, `Z` of degrees `a`, `b`, `c`; for homogeneous objects of degrees `a`, `b`, `c` it is
`ω a b c` times the associativity isomorphism of `C`. Its unit isomorphisms `𝟙 ⊗ X ≅ X` and
`X ⊗ 𝟙 ≅ X` are those of `C` multiplied, on the part of `X` of degree `a`, by `(ω 1 1 a)⁻¹` and
by `ω a 1 1`; for a normalized `ω` these scalars are `1` and the unit isomorphisms are those of
`C`.

Convention: the unit isomorphisms of the twist are the ones that the unit object of `C` and the twisted associativity isomorphism determine (the cited Exercise 2.3.9), so every 3-cocycle is allowed, normalized or not; the twist is the tuple of the type of objects and its four structures.

See more: egno-tensor-categories p.283
See more: egno-tensor-categories p.45 -/
noncomputable def Twist [DecidableEq G] [MonoidalPreadditive C]
    [MonoidalLinear k C] (γ : Grading G C) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) :
    (D : Type u) × (_ : Category.{v} D) × (_ : Preadditive D) × (_ : Linear k D) ×
      MonoidalCategory D :=
  ⟨C, inferInstance, inferInstance, inferInstance, twistMonoidal γ ω hω⟩

namespace Twist

variable [DecidableEq G] [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

noncomputable instance instCategory : Category.{v} (γ.Twist ω hω).1 :=
  (γ.Twist ω hω).2.1

noncomputable instance instPreadditive : Preadditive (γ.Twist ω hω).1 :=
  (γ.Twist ω hω).2.2.1

noncomputable instance instLinear : Linear k (γ.Twist ω hω).1 :=
  (γ.Twist ω hω).2.2.2.1

noncomputable instance monoidalCategory : MonoidalCategory (γ.Twist ω hω).1 :=
  (γ.Twist ω hω).2.2.2.2

instance monoidalPreadditiveB : MonoidalPreadditive (γ.Twist ω hω).1 where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add _ _ := MonoidalPreadditive.whiskerLeft_add (C := C) _ _
  add_whiskerRight _ _ := MonoidalPreadditive.add_whiskerRight (C := C) _ _

instance monoidalLinear : MonoidalLinear k (γ.Twist ω hω).1 where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul (C := C) X r f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (C := C) r f X

end Twist

end Grading

end TensorCat
