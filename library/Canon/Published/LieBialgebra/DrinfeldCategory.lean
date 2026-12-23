/-
The Drinfeld category of a Lie bialgebra, after P. Etingof and D. Kazhdan.
-/
import Canon.Lemmas.FormalHom.Basic
import Canon.Published.LieBialgebra.DrinfeldYetter
import Mathlib.CategoryTheory.Category.Basic

/-!
# The Drinfeld category of a Lie bialgebra

The Drinfeld category of a Lie bialgebra has the Drinfeld–Yetter modules as objects, and the formal
series in `ℏ` of morphisms of Drinfeld–Yetter modules as morphisms. An object `V` stands for the
module `V[[ℏ]]`: a series `∑ fₙ ℏⁿ` of linear maps `V → W` is an `ℏ`-linear map from `V[[ℏ]]` to
`W[[ℏ]]`, and the composite of two series is their Cauchy product.

## Main definitions

* `Published.LieBialgebra.DrinfeldCategory B`: the objects.
* `Published.LieBialgebra.DrinfeldCategory.Hom X Y`: the morphisms, which make it a category.
-/

open CategoryTheory TensorProduct

namespace Published.LieBialgebra

universe v u w

variable {R : Type u} {L : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]

namespace DrinfeldYetterModule.IsHom

variable {B : LieBialgebra R L} {V W Z : Type*} [AddCommGroup V] [Module R V] [LieRingModule L V]
  [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
  [AddCommGroup Z] [Module R Z] [LieRingModule L Z] [LieModule R L Z]
  {M : DrinfeldYetterModule B V} {N : DrinfeldYetterModule B W} {P : DrinfeldYetterModule B Z}

/-- The identity is a morphism of Drinfeld–Yetter modules. -/
theorem id (M : DrinfeldYetterModule B V) : IsHom LieHom.id M M LinearMap.id :=
  ⟨fun _ _ => rfl, LinearMap.ext fun v => LinearMap.congr_fun TensorProduct.map_id (M.coaction v)⟩

/-- The composite of two morphisms of Drinfeld–Yetter modules is one. -/
theorem comp {f : V →ₗ[R] W} {g : W →ₗ[R] Z} (hg : IsHom LieHom.id N P g)
    (hf : IsHom LieHom.id M N f) : IsHom LieHom.id M P (g ∘ₗ f) := by
  refine ⟨fun x v => ?_, ?_⟩
  · rw [LinearMap.comp_apply, hf.map_lie, hg.map_lie]
    rfl
  · rw [← LinearMap.comp_assoc, ← hg.map_coaction, LinearMap.comp_assoc, ← hf.map_coaction,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
    rfl

/-- A finite sum of morphisms of Drinfeld–Yetter modules is one. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → (V →ₗ[R] W)}
    (h : ∀ i ∈ s, IsHom LieHom.id M N (f i)) : IsHom LieHom.id M N (∑ i ∈ s, f i) := by
  refine ⟨fun x v => ?_, LinearMap.ext fun v => ?_⟩
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, lie_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).map_lie x v
  · have h₁ : (∑ i ∈ s, f i).lTensor L = ∑ i ∈ s, (f i).lTensor L :=
      map_sum (LinearMap.lTensorHom L) f s
    change (∑ i ∈ s, f i).lTensor L (M.coaction v) = N.coaction ((∑ i ∈ s, f i) v)
    rw [h₁, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi => LinearMap.congr_fun (h i hi).map_coaction v

/-- The constant series of a morphism of Drinfeld–Yetter modules consists of morphisms. -/
theorem const {f : V →ₗ[R] W} (hf : IsHom LieHom.id M N f) (n : ℕ) :
    IsHom LieHom.id M N (FormalHom.const f n) := by
  cases n with
  | zero => exact hf
  | succ n => exact .sum (∅ : Finset ℕ) (f := fun _ => f) (by simp)

end DrinfeldYetterModule.IsHom

/-- An object of the Drinfeld category of a Lie bialgebra `B`: a Drinfeld–Yetter module over `B`,
which stands for the module of formal series in `ℏ` with coefficients in it.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: standard notion (Etingof–Kazhdan, Quantization of Lie bialgebras, II)
Convention: the type of the objects; the morphisms are `DrinfeldCategory.Hom`. The source takes the modules of the Lie algebra of a Manin triple; for a finite free Lie bialgebra and its double these are the Drinfeld–Yetter modules, which are taken here for every Lie bialgebra. -/
structure DrinfeldCategory (B : LieBialgebra R L) where
  /-- The underlying module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [lieRingModule : LieRingModule L carrier]
  [lieModule : LieModule R L carrier]
  /-- The structure of a Drinfeld–Yetter module. -/
  str : DrinfeldYetterModule B carrier

namespace DrinfeldCategory

variable {B : LieBialgebra R L}

instance (X : DrinfeldCategory.{v} B) : AddCommGroup X.carrier :=
  X.addCommGroup

instance (X : DrinfeldCategory.{v} B) : Module R X.carrier :=
  X.module

instance (X : DrinfeldCategory.{v} B) : LieRingModule L X.carrier :=
  X.lieRingModule

instance (X : DrinfeldCategory.{v} B) : LieModule R L X.carrier :=
  X.lieModule

/-- A morphism of the Drinfeld category: a formal series `∑ fₙ ℏⁿ` of morphisms of Drinfeld–Yetter
modules.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6 -/
@[ext]
structure Hom (X Y : DrinfeldCategory.{v} B) where
  /-- The coefficients of the series. -/
  coeff : ℕ → (X.carrier →ₗ[R] Y.carrier)
  isHom : ∀ n, DrinfeldYetterModule.IsHom LieHom.id X.str Y.str (coeff n)

/-- The Drinfeld category: the identity is the constant series of the identity map, and the
composite of two series is their Cauchy product. -/
instance : Category (DrinfeldCategory.{v} B) where
  Hom X Y := Hom X Y
  id X := ⟨FormalHom.const LinearMap.id, .const (.id X.str)⟩
  comp f g := ⟨FormalHom.comp g.coeff f.coeff, fun _ =>
    .sum _ fun p _ => (g.isHom p.1).comp (f.isHom p.2)⟩
  id_comp f := Hom.ext (FormalHom.comp_const_id f.coeff)
  comp_id f := Hom.ext (FormalHom.const_id_comp f.coeff)
  assoc f g h := Hom.ext (FormalHom.comp_assoc h.coeff g.coeff f.coeff).symm

end DrinfeldCategory

end Published.LieBialgebra
