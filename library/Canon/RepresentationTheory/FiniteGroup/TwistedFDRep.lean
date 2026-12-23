import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The category of projective representations with a given Schur multiplier

For a field `k`, a group `L` and `ψ : L → L → kˣ`, a `ψ`-projective representation of `L` is a
finite-dimensional vector space with an invertible operator `ρ g` for each `g` in `L`, such that
`ρ g ∘ ρ h = ψ g h • ρ (g * h)`. With the linear maps that commute with these operators they
form a category.

## Main definitions

* `RepresentationTheory.TwistedFDRep.Obj k L ψ`: the `ψ`-projective representations of `L` over
  `k`, with the space `X.V` and the operators `X.ρ g` of such an `X`.
* `RepresentationTheory.TwistedFDRep`: the category that they form; a morphism `f` is a linear
  map `TwistedFDRep.toLinearMap f` of the underlying spaces that commutes with the operators.
  It is a `k`-linear category.

That this category is abelian, that its objects and morphisms are those of the finite-dimensional
modules of the twisted group algebra, and the Pauli matrices as a simple object for the
four-group are in `Canon.RepresentationTheory.FiniteGroup.TwistedFDRep.Sanity`.
-/

open CategoryTheory

namespace RepresentationTheory

universe w u₁ u

namespace TwistedFDRep

/-- The `ψ`-projective representations of the group `L` over the field `k`: the pairs of a
finite-dimensional `k`-vector space `V` and a map `ρ` from `L` to the invertible operators of `V`
such that `ρ g ∘ ρ h = ψ g h • ρ (g * h)` for all `g` and `h`. -/
def Obj (k : Type w) [Field k] (L : Type u₁) [Group L] (ψ : L → L → kˣ) :
    Type (max w u₁ (u + 1)) :=
  Σ V : FGModuleCat.{u} k, { ρ : L → LinearMap.GeneralLinearGroup k V //
    ∀ g h : L, (ρ g : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V) = (ψ g h : k) • (ρ (g * h) : V →ₗ[k] V) }

namespace Obj

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L → L → kˣ}

/-- The underlying vector space of a projective representation. -/
def V (X : Obj.{w, u₁, u} k L ψ) : Type u :=
  X.1

instance addCommGroup (X : Obj.{w, u₁, u} k L ψ) : AddCommGroup X.V :=
  (inferInstance : AddCommGroup (X.1 : Type u))

instance module (X : Obj.{w, u₁, u} k L ψ) : Module k X.V :=
  (inferInstance : Module k (X.1 : Type u))

instance finiteDimensional (X : Obj.{w, u₁, u} k L ψ) : FiniteDimensional k X.V :=
  (inferInstance : FiniteDimensional k (X.1 : Type u))

/-- The invertible operator by which an element of the group acts. -/
def ρ (X : Obj.{w, u₁, u} k L ψ) (g : L) : LinearMap.GeneralLinearGroup k X.V :=
  X.2.1 g

/-- The operators multiply as the group does, up to the scalar `ψ g h`. -/
theorem map_mul (X : Obj.{w, u₁, u} k L ψ) (g h : L) :
    (X.ρ g : X.V →ₗ[k] X.V) ∘ₗ (X.ρ h : X.V →ₗ[k] X.V) =
      (ψ g h : k) • (X.ρ (g * h) : X.V →ₗ[k] X.V) :=
  X.2.2 g h

/-- The projective representation on a finite-dimensional vector space with given operators. -/
def mk (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : L → LinearMap.GeneralLinearGroup k V)
    (map_mul : ∀ g h : L,
      (ρ g : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V) = (ψ g h : k) • (ρ (g * h) : V →ₗ[k] V)) :
    Obj.{w, u₁, u} k L ψ :=
  ⟨.of k V, ρ, map_mul⟩

@[simp]
theorem ρ_mk (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : L → LinearMap.GeneralLinearGroup k V)
    (map_mul : ∀ g h : L,
      (ρ g : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V) = (ψ g h : k) • (ρ (g * h) : V →ₗ[k] V)) (g : L) :
    (mk V ρ map_mul).ρ g = ρ g :=
  rfl

end Obj

end TwistedFDRep

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L → L → kˣ}

/-- The category `Rep^ψ(L)` of the `ψ`-projective representations of the group `L` over the
field `k`. Its objects are the finite-dimensional `k`-vector spaces `V` with an invertible
operator `ρ g` for each `g` in `L` such that `ρ g ∘ ρ h = ψ g h • ρ (g * h)`; its morphisms are
the linear maps of the underlying spaces that commute with the operators of every element of
`L`, composed as maps.

See more: egno-tensor-categories p.153
See more: egno-tensor-categories p.154
Convention: `L` is any group and `ψ` any function `L → L → kˣ`; the source takes `L` finite and `ψ` a 2-cocycle, and if `ψ` is not a 2-cocycle the only objects are zero spaces (`TwistedFDRepSanity.subsingleton_of_not_cocycle`). `ψ` need not be normalised: `ρ 1` is the scalar `ψ 1 1`. -/
instance TwistedFDRep : Category (TwistedFDRep.Obj.{w, u₁, u} k L ψ) where
  Hom X Y := { f : X.V →ₗ[k] Y.V //
    ∀ g : L, f ∘ₗ (X.ρ g : X.V →ₗ[k] X.V) = (Y.ρ g : Y.V →ₗ[k] Y.V) ∘ₗ f }
  id X := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun h => by
    rw [LinearMap.comp_assoc, f.2 h, ← LinearMap.comp_assoc, g.2 h, LinearMap.comp_assoc]⟩
  id_comp _ := Subtype.ext (LinearMap.comp_id _)
  comp_id _ := Subtype.ext (LinearMap.id_comp _)
  assoc _ _ _ := Subtype.ext (LinearMap.comp_assoc _ _ _).symm

namespace TwistedFDRep

/-- The linear map of the underlying spaces that a morphism is. -/
def toLinearMap {X Y : Obj.{w, u₁, u} k L ψ} (f : X ⟶ Y) : X.V →ₗ[k] Y.V :=
  f.1

/-- A morphism commutes with the operators of every element of the group. -/
theorem toLinearMap_comp_ρ {X Y : Obj.{w, u₁, u} k L ψ} (f : X ⟶ Y) (g : L) :
    toLinearMap f ∘ₗ (X.ρ g : X.V →ₗ[k] X.V) = (Y.ρ g : Y.V →ₗ[k] Y.V) ∘ₗ toLinearMap f :=
  f.2 g

@[ext]
theorem hom_ext {X Y : Obj.{w, u₁, u} k L ψ} {f g : X ⟶ Y}
    (h : toLinearMap f = toLinearMap g) : f = g :=
  Subtype.ext h

@[simp]
theorem toLinearMap_id (X : Obj.{w, u₁, u} k L ψ) : toLinearMap (𝟙 X) = LinearMap.id :=
  rfl

@[simp]
theorem toLinearMap_comp {X Y Z : Obj.{w, u₁, u} k L ψ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toLinearMap (f ≫ g) = toLinearMap g ∘ₗ toLinearMap f :=
  rfl

instance preadditive : Preadditive (Obj.{w, u₁, u} k L ψ) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨0, fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => ⟨f.1 + g.1, fun h => by
      rw [LinearMap.add_comp, LinearMap.comp_add, f.2 h, g.2 h]⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.1, fun h => by
      rw [LinearMap.neg_comp, LinearMap.comp_neg, f.2 h]⟩⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.1 - g.1, fun h => by
      rw [LinearMap.sub_comp, LinearMap.comp_sub, f.2 h, g.2 h]⟩⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.1, fun h => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, f.2 h]⟩⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.1, fun h => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, f.2 h]⟩⟩
    Function.Injective.addCommGroup (fun f : X ⟶ Y => f.1) Subtype.val_injective rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

@[simp]
theorem toLinearMap_zero (X Y : Obj.{w, u₁, u} k L ψ) : toLinearMap (0 : X ⟶ Y) = 0 :=
  rfl

@[simp]
theorem toLinearMap_add {X Y : Obj.{w, u₁, u} k L ψ} (f g : X ⟶ Y) :
    toLinearMap (f + g) = toLinearMap f + toLinearMap g :=
  rfl

instance linear : Linear k (Obj.{w, u₁, u} k L ψ) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun c f => ⟨c • f.1, fun h => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, f.2 h]⟩⟩
    Function.Injective.module k
      (⟨⟨fun f : X ⟶ Y => f.1, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ Y) →+ (X.V →ₗ[k] Y.V))
      Subtype.val_injective (fun _ _ => rfl)
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

@[simp]
theorem toLinearMap_smul {X Y : Obj.{w, u₁, u} k L ψ} (c : k) (f : X ⟶ Y) :
    toLinearMap (c • f) = c • toLinearMap f :=
  rfl

end TwistedFDRep

end RepresentationTheory
