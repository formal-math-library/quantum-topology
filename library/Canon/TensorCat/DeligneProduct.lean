import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.TensorCat.MatCompletion
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Deligne tensor product of linear categories, constructed

For `k`-linear categories `K` and `L` the `k`-linear product `K ⊗ₖ L` has the pairs `(X, Y)`
as objects, the tensor products `Hom(X, X') ⊗ₖ Hom(Y, Y')` as morphism spaces and the
factorwise composition.  Müger's product `K ⊠ L` is its completion under finite direct sums:
the finite families of pairs, with the matrices of morphisms of `K ⊗ₖ L`.

This file constructs both (`TensorCat.LinearProduct`, `TensorCat.DeligneProduct`).  When `K`
and `L` are monoidal with bilinear tensor products, `K ⊗ₖ L` is monoidal factorwise and the
completion is monoidal by distributing the tensor product over the summands
(`TensorCat.LinearProduct.matMonoidalCategory`); when they are braided, so are `K ⊗ₖ L` and
`K ⊠ L`, by the tensors `c ⊗ c` of the two braidings
(`TensorCat.DeligneProduct.braidedCategory`).

`TensorCat.IsDeligneProduct` is the property of a functor `K × L ⥤ E` of exhibiting `E` as
this completion.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct

universe w v u₁ u₂

/-- The objects of the `k`-linear product `K ⊗ₖ L` of two `k`-linear categories: the pairs of
an object of `K` and an object of `L`. -/
def LinearProduct (_k : Type w) (K : Type u₁) (L : Type u₂) : Type max u₁ u₂ :=
  K × L

namespace LinearProduct

section Linear

variable {k : Type w} [CommRing k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The `k`-linear product `K ⊗ₖ L`: the morphisms from `(X, Y)` to `(X', Y')` are the
elements of `Hom(X, X') ⊗ₖ Hom(Y, Y')`, the identity of `(X, Y)` is `𝟙 X ⊗ 𝟙 Y`, and
composition is the bilinear extension of `(f ⊗ g) ≫ (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`. -/
instance category : Category.{v} (LinearProduct k K L) where
  Hom p q := (p.1 ⟶ q.1) ⊗[k] (p.2 ⟶ q.2)
  id p := 𝟙 p.1 ⊗ₜ[k] 𝟙 p.2
  comp {p q r} s t :=
    TensorProduct.map₂ (Linear.comp p.1 q.1 r.1) (Linear.comp p.2 q.2 r.2) s t
  id_comp := map₂_comp_id_left
  comp_id := map₂_comp_id_right
  assoc := map₂_comp_assoc

/-- The morphism spaces of `K ⊗ₖ L` are the tensor products, as abelian groups. -/
instance preadditive : Preadditive (LinearProduct k K L) where
  homGroup p q := inferInstanceAs (AddCommGroup ((p.1 ⟶ q.1) ⊗[k] (p.2 ⟶ q.2)))
  add_comp p q r s s' t :=
    (TensorProduct.map₂ (Linear.comp p.1 q.1 r.1) (Linear.comp p.2 q.2 r.2)).map_add₂ s s' t
  comp_add p q r s t t' :=
    (TensorProduct.map₂ (Linear.comp p.1 q.1 r.1) (Linear.comp p.2 q.2 r.2) s).map_add t t'

/-- The morphism spaces of `K ⊗ₖ L` are the tensor products, as vector spaces. -/
instance linear : Linear k (LinearProduct k K L) where
  homModule p q := inferInstanceAs (Module k ((p.1 ⟶ q.1) ⊗[k] (p.2 ⟶ q.2)))
  smul_comp p q r a s t :=
    (TensorProduct.map₂ (Linear.comp p.1 q.1 r.1) (Linear.comp p.2 q.2 r.2)).map_smul₂ a s t
  comp_smul p q r s a t :=
    (TensorProduct.map₂ (Linear.comp p.1 q.1 r.1) (Linear.comp p.2 q.2 r.2) s).map_smul a t

/-- The morphism `f ⊗ g` of `K ⊗ₖ L` given by a morphism `f` of `K` and a morphism `g` of
`L`. -/
def homMk {p q : LinearProduct k K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) : p ⟶ q :=
  f ⊗ₜ[k] g

/-- The identity of a pair is the tensor of the two identities. -/
theorem id_eq (p : LinearProduct k K L) : 𝟙 p = homMk (𝟙 p.1) (𝟙 p.2) :=
  rfl

/-- Composition is factorwise on the tensors: `(f ⊗ g) ≫ (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`. -/
@[simp]
theorem homMk_comp_homMk {p q r : LinearProduct k K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2)
    (f' : q.1 ⟶ r.1) (g' : q.2 ⟶ r.2) :
    homMk f g ≫ homMk f' g' = homMk (f ≫ f') (g ≫ g') :=
  rfl

/-- The tensor `f ⊗ g` is additive in `f`. -/
theorem homMk_add_left {p q : LinearProduct k K L} (f f' : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    homMk (f + f') g = homMk f g + homMk f' g :=
  TensorProduct.add_tmul f f' g

/-- The tensor `f ⊗ g` is additive in `g`. -/
theorem homMk_add_right {p q : LinearProduct k K L} (f : p.1 ⟶ q.1) (g g' : p.2 ⟶ q.2) :
    homMk f (g + g') = homMk f g + homMk f g' :=
  TensorProduct.tmul_add f g g'

/-- A scalar on the first factor of a tensor `f ⊗ g` comes out. -/
theorem homMk_smul_left {p q : LinearProduct k K L} (a : k) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    homMk (a • f) g = a • homMk f g :=
  (TensorProduct.smul_tmul' a f g).symm

/-- A scalar on the second factor of a tensor `f ⊗ g` comes out. -/
theorem homMk_smul_right {p q : LinearProduct k K L} (a : k) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    homMk f (a • g) = a • homMk f g :=
  TensorProduct.tmul_smul a f g

/-- The tensor `0 ⊗ g` is zero. -/
@[simp]
theorem homMk_zero_left {p q : LinearProduct k K L} (g : p.2 ⟶ q.2) :
    homMk (0 : p.1 ⟶ q.1) g = 0 :=
  TensorProduct.zero_tmul _ g

/-- The tensor `f ⊗ 0` is zero. -/
@[simp]
theorem homMk_zero_right {p q : LinearProduct k K L} (f : p.1 ⟶ q.1) :
    homMk f (0 : p.2 ⟶ q.2) = 0 :=
  TensorProduct.tmul_zero _ f

/-- A property of the morphisms of `K ⊗ₖ L` that holds for the tensors `f ⊗ g` and is stable
under sums holds for all of them. -/
theorem hom_induction {p q : LinearProduct k K L} {motive : (p ⟶ q) → Prop}
    (homMk : ∀ (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2), motive (homMk f g))
    (add : ∀ s t : p ⟶ q, motive s → motive t → motive (s + t)) (s : p ⟶ q) : motive s :=
  TensorProduct.induction_on s (by simpa using homMk 0 0) homMk add

/-- The isomorphism `e ⊗ e'` of `K ⊗ₖ L` given by an isomorphism `e` of `K` and an
isomorphism `e'` of `L`. -/
def isoMk {p q : LinearProduct k K L} (e : p.1 ≅ q.1) (e' : p.2 ≅ q.2) : p ≅ q where
  hom := homMk e.hom e'.hom
  inv := homMk e.inv e'.inv
  hom_inv_id := by rw [homMk_comp_homMk, e.hom_inv_id, e'.hom_inv_id, id_eq]
  inv_hom_id := by rw [homMk_comp_homMk, e.inv_hom_id, e'.inv_hom_id, id_eq]

end Linear

end LinearProduct

/-- The tensor product of morphisms of a `k`-linear monoidal category whose tensor product is
bilinear on morphisms, as a bilinear map `(f, g) ↦ f ⊗ g`. -/
def tensorHomₗ (k : Type w) [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X Y X' Y' : C) :
    (X ⟶ Y) →ₗ[k] (X' ⟶ Y') →ₗ[k] (X ⊗ X' ⟶ Y ⊗ Y') :=
  LinearMap.mk₂ k (fun f g => f ⊗ₘ g)
    (fun f f' g => MonoidalPreadditive.add_tensor f f' g)
    (fun a f g => by simp [tensorHom_def])
    (fun f g g' => MonoidalPreadditive.tensor_add f g g')
    (fun a f g => by simp [tensorHom_def])

namespace LinearProduct

section Monoidal

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of two objects of `K ⊗ₖ L`, factorwise:
`(X, Y) ⊗ (X', Y') = (X ⊗ X', Y ⊗ Y')`. -/
abbrev tensorObj (p q : LinearProduct k K L) : LinearProduct k K L :=
  (p.1 ⊗ q.1, p.2 ⊗ q.2)

/-- The tensor product of two morphisms of `K ⊗ₖ L`: the bilinear extension of
`(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`. -/
def tensorHom {p q p' q' : LinearProduct k K L} (s : p ⟶ q) (t : p' ⟶ q') :
    tensorObj p p' ⟶ tensorObj q q' :=
  TensorProduct.map₂ (tensorHomₗ k p.1 q.1 p'.1 q'.1) (tensorHomₗ k p.2 q.2 p'.2 q'.2) s t

/-- The tensor product of two tensors is taken factorwise:
`(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`. -/
@[simp]
theorem tensorHom_homMk {p q p' q' : LinearProduct k K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2)
    (f' : p'.1 ⟶ q'.1) (g' : p'.2 ⟶ q'.2) :
    tensorHom (homMk f g) (homMk f' g') =
      homMk (p := tensorObj p p') (q := tensorObj q q') (f ⊗ₘ f') (g ⊗ₘ g') :=
  rfl

/-- The tensor product of morphisms of `K ⊗ₖ L` is additive in its first argument. -/
theorem tensorHom_add_left {p q p' q' : LinearProduct k K L} (s s' : p ⟶ q) (t : p' ⟶ q') :
    tensorHom (s + s') t = tensorHom s t + tensorHom s' t :=
  (TensorProduct.map₂ (tensorHomₗ k p.1 q.1 p'.1 q'.1)
    (tensorHomₗ k p.2 q.2 p'.2 q'.2)).map_add₂ s s' t

/-- The tensor product of morphisms of `K ⊗ₖ L` is additive in its second argument. -/
theorem tensorHom_add_right {p q p' q' : LinearProduct k K L} (s : p ⟶ q) (t t' : p' ⟶ q') :
    tensorHom s (t + t') = tensorHom s t + tensorHom s t' :=
  (TensorProduct.map₂ (tensorHomₗ k p.1 q.1 p'.1 q'.1)
    (tensorHomₗ k p.2 q.2 p'.2 q'.2) s).map_add t t'

/-- The factorwise tensor product of `K ⊗ₖ L`: the unit is `(𝟙, 𝟙)`, and the associator and
the unitors are the tensors `α ⊗ α`, `λ ⊗ λ`, `ρ ⊗ ρ` of those of `K` and `L`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (LinearProduct k K L) where
  tensorObj := tensorObj
  whiskerLeft p _ _ t := tensorHom (𝟙 p) t
  whiskerRight s q := tensorHom s (𝟙 q)
  tensorHom := tensorHom
  tensorUnit := (𝟙_ K, 𝟙_ L)
  associator p q r := isoMk (α_ p.1 q.1 r.1) (α_ p.2 q.2 r.2)
  leftUnitor p := isoMk (λ_ p.1) (λ_ p.2)
  rightUnitor p := isoMk (ρ_ p.1) (ρ_ p.2)

/-- The tensor product of two identities of `K ⊗ₖ L` is the identity. -/
theorem tensorHom_id_id (p q : LinearProduct k K L) : tensorHom (𝟙 p) (𝟙 q) = 𝟙 (tensorObj p q) := by
  rw [id_eq, id_eq, tensorHom_homMk, MonoidalCategory.id_tensorHom_id,
    MonoidalCategory.id_tensorHom_id]
  rfl

/-- The tensor product of morphisms of `K ⊗ₖ L` is compatible with composition. -/
theorem tensorHom_comp_tensorHom {p₁ q₁ r₁ p₂ q₂ r₂ : LinearProduct k K L} (s₁ : p₁ ⟶ q₁)
    (s₂ : p₂ ⟶ q₂) (t₁ : q₁ ⟶ r₁) (t₂ : q₂ ⟶ r₂) :
    tensorHom s₁ s₂ ≫ tensorHom t₁ t₂ = tensorHom (s₁ ≫ t₁) (s₂ ≫ t₂) := by
  induction s₁ using hom_induction with
  | add s s' hs hs' => simp only [tensorHom_add_left, Preadditive.add_comp, hs, hs']
  | homMk f₁ g₁ =>
    induction s₂ using hom_induction with
    | add s s' hs hs' => simp only [tensorHom_add_right, Preadditive.add_comp, hs, hs']
    | homMk f₂ g₂ =>
      induction t₁ using hom_induction with
      | add t t' ht ht' => simp only [tensorHom_add_left, Preadditive.comp_add, ht, ht']
      | homMk f₁' g₁' =>
        induction t₂ using hom_induction with
        | add t t' ht ht' => simp only [tensorHom_add_right, Preadditive.comp_add, ht, ht']
        | homMk f₂' g₂' =>
          simp only [tensorHom_homMk, homMk_comp_homMk,
            MonoidalCategory.tensorHom_comp_tensorHom]

/-- The associator of `K ⊗ₖ L` is natural. -/
theorem associator_naturality {p₁ p₂ p₃ q₁ q₂ q₃ : LinearProduct k K L} (s₁ : p₁ ⟶ q₁)
    (s₂ : p₂ ⟶ q₂) (s₃ : p₃ ⟶ q₃) :
    tensorHom (tensorHom s₁ s₂) s₃ ≫ (α_ q₁ q₂ q₃).hom =
      (α_ p₁ p₂ p₃).hom ≫ tensorHom s₁ (tensorHom s₂ s₃) := by
  induction s₁ using hom_induction with
  | add s s' hs hs' =>
    simp only [tensorHom_add_left, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | homMk f₁ g₁ =>
    induction s₂ using hom_induction with
    | add s s' hs hs' =>
      simp only [tensorHom_add_left, tensorHom_add_right, Preadditive.add_comp,
        Preadditive.comp_add, hs, hs']
    | homMk f₂ g₂ =>
      induction s₃ using hom_induction with
      | add s s' hs hs' =>
        simp only [tensorHom_add_right, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
      | homMk f₃ g₃ =>
        exact congrArg₂ (homMk (p := (p₁ ⊗ p₂) ⊗ p₃) (q := q₁ ⊗ (q₂ ⊗ q₃)))
          (MonoidalCategory.associator_naturality f₁ f₂ f₃)
          (MonoidalCategory.associator_naturality g₁ g₂ g₃)

/-- The left unitor of `K ⊗ₖ L` is natural. -/
theorem leftUnitor_naturality {p q : LinearProduct k K L} (s : p ⟶ q) :
    tensorHom (𝟙 (𝟙_ (LinearProduct k K L))) s ≫ (λ_ q).hom = (λ_ p).hom ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    simp only [tensorHom_add_right, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | homMk f g =>
    exact congrArg₂ (homMk (p := 𝟙_ (LinearProduct k K L) ⊗ p) (q := q))
      (show (𝟙 (𝟙_ K) ⊗ₘ f) ≫ (λ_ q.1).hom = (λ_ p.1).hom ≫ f by simp)
      (show (𝟙 (𝟙_ L) ⊗ₘ g) ≫ (λ_ q.2).hom = (λ_ p.2).hom ≫ g by simp)

/-- The right unitor of `K ⊗ₖ L` is natural. -/
theorem rightUnitor_naturality {p q : LinearProduct k K L} (s : p ⟶ q) :
    tensorHom s (𝟙 (𝟙_ (LinearProduct k K L))) ≫ (ρ_ q).hom = (ρ_ p).hom ≫ s := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    simp only [tensorHom_add_left, Preadditive.add_comp, Preadditive.comp_add, hs, hs']
  | homMk f g =>
    exact congrArg₂ (homMk (p := p ⊗ 𝟙_ (LinearProduct k K L)) (q := q))
      (show (f ⊗ₘ 𝟙 (𝟙_ K)) ≫ (ρ_ q.1).hom = (ρ_ p.1).hom ≫ f by simp)
      (show (g ⊗ₘ 𝟙 (𝟙_ L)) ≫ (ρ_ q.2).hom = (ρ_ p.2).hom ≫ g by simp)

/-- The pentagon identity of `K ⊗ₖ L`, from those of `K` and `L`. -/
theorem pentagon (p q r t : LinearProduct k K L) :
    tensorHom (α_ p q r).hom (𝟙 t) ≫ (α_ p (q ⊗ r) t).hom ≫ tensorHom (𝟙 p) (α_ q r t).hom =
      (α_ (p ⊗ q) r t).hom ≫ (α_ p q (r ⊗ t)).hom :=
  congrArg₂ (homMk (p := ((p ⊗ q) ⊗ r) ⊗ t) (q := p ⊗ (q ⊗ (r ⊗ t))))
    (show ((α_ p.1 q.1 r.1).hom ⊗ₘ 𝟙 t.1) ≫ (α_ p.1 (q.1 ⊗ r.1) t.1).hom ≫
        (𝟙 p.1 ⊗ₘ (α_ q.1 r.1 t.1).hom) =
      (α_ (p.1 ⊗ q.1) r.1 t.1).hom ≫ (α_ p.1 q.1 (r.1 ⊗ t.1)).hom by simp)
    (show ((α_ p.2 q.2 r.2).hom ⊗ₘ 𝟙 t.2) ≫ (α_ p.2 (q.2 ⊗ r.2) t.2).hom ≫
        (𝟙 p.2 ⊗ₘ (α_ q.2 r.2 t.2).hom) =
      (α_ (p.2 ⊗ q.2) r.2 t.2).hom ≫ (α_ p.2 q.2 (r.2 ⊗ t.2)).hom by simp)

/-- The triangle identity of `K ⊗ₖ L`, from those of `K` and `L`. -/
theorem triangle (p q : LinearProduct k K L) :
    (α_ p (𝟙_ (LinearProduct k K L)) q).hom ≫ tensorHom (𝟙 p) (λ_ q).hom =
      tensorHom (ρ_ p).hom (𝟙 q) :=
  congrArg₂ (homMk (p := (p ⊗ 𝟙_ (LinearProduct k K L)) ⊗ q) (q := p ⊗ q))
    (show (α_ p.1 (𝟙_ K) q.1).hom ≫ (𝟙 p.1 ⊗ₘ (λ_ q.1).hom) = (ρ_ p.1).hom ⊗ₘ 𝟙 q.1 by simp)
    (show (α_ p.2 (𝟙_ L) q.2).hom ≫ (𝟙 p.2 ⊗ₘ (λ_ q.2).hom) = (ρ_ p.2).hom ⊗ₘ 𝟙 q.2 by simp)

/-- `K ⊗ₖ L` is a monoidal category under the factorwise tensor product. -/
instance monoidalCategory : MonoidalCategory (LinearProduct k K L) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

/-- The tensor product of `K ⊗ₖ L` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (LinearProduct k K L) where
  whiskerLeft_zero {p q r} :=
    (TensorProduct.map₂ (tensorHomₗ k p.1 p.1 q.1 r.1) (tensorHomₗ k p.2 p.2 q.2 r.2)
      (𝟙 p)).map_zero
  zero_whiskerRight {p q r} :=
    LinearMap.map_zero₂ (TensorProduct.map₂ (tensorHomₗ k q.1 r.1 p.1 p.1)
      (tensorHomₗ k q.2 r.2 p.2 p.2)) (𝟙 p)
  whiskerLeft_add {p _ _} s t := tensorHom_add_right (𝟙 p) s t
  add_whiskerRight {p _ _} s t := tensorHom_add_left s t (𝟙 p)

end Monoidal

section Braided

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- The factorwise braiding of `K ⊗ₖ L`: the tensor `c ⊗ c` of the braidings of `K` and of
`L`, `c_{(X, Y), (X', Y')} = c_{X, X'} ⊗ c_{Y, Y'}`. -/
def braiding (p q : LinearProduct k K L) : p ⊗ q ≅ q ⊗ p :=
  isoMk (β_ p.1 q.1) (β_ p.2 q.2)

/-- The factorwise braiding of `K ⊗ₖ L` is natural. -/
theorem braiding_naturality {p q p' q' : LinearProduct k K L} (s : p ⟶ q) (t : p' ⟶ q') :
    tensorHom s t ≫ (braiding q q').hom = (braiding p p').hom ≫ tensorHom t s := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    simp only [tensorHom_add_left, tensorHom_add_right, Preadditive.add_comp,
      Preadditive.comp_add, hs, hs']
  | homMk f g =>
    induction t using hom_induction with
    | add t t' ht ht' =>
      simp only [tensorHom_add_left, tensorHom_add_right, Preadditive.add_comp,
        Preadditive.comp_add, ht, ht']
    | homMk f' g' =>
      exact congrArg₂ (homMk (p := p ⊗ p') (q := q' ⊗ q))
        (BraidedCategory.braiding_naturality f f') (BraidedCategory.braiding_naturality g g')

/-- The first hexagon identity of the factorwise braiding, from those of `K` and `L`. -/
theorem hexagon_forward (p q r : LinearProduct k K L) :
    (α_ p q r).hom ≫ (braiding p (q ⊗ r)).hom ≫ (α_ q r p).hom =
      tensorHom (braiding p q).hom (𝟙 r) ≫ (α_ q p r).hom ≫ tensorHom (𝟙 q) (braiding p r).hom :=
  congrArg₂ (homMk (p := (p ⊗ q) ⊗ r) (q := q ⊗ (r ⊗ p)))
    (show (α_ p.1 q.1 r.1).hom ≫ (β_ p.1 (q.1 ⊗ r.1)).hom ≫ (α_ q.1 r.1 p.1).hom =
        ((β_ p.1 q.1).hom ⊗ₘ 𝟙 r.1) ≫ (α_ q.1 p.1 r.1).hom ≫ (𝟙 q.1 ⊗ₘ (β_ p.1 r.1).hom) by simp)
    (show (α_ p.2 q.2 r.2).hom ≫ (β_ p.2 (q.2 ⊗ r.2)).hom ≫ (α_ q.2 r.2 p.2).hom =
        ((β_ p.2 q.2).hom ⊗ₘ 𝟙 r.2) ≫ (α_ q.2 p.2 r.2).hom ≫ (𝟙 q.2 ⊗ₘ (β_ p.2 r.2).hom) by simp)

/-- The second hexagon identity of the factorwise braiding, from those of `K` and `L`. -/
theorem hexagon_reverse (p q r : LinearProduct k K L) :
    (α_ p q r).inv ≫ (braiding (p ⊗ q) r).hom ≫ (α_ r p q).inv =
      tensorHom (𝟙 p) (braiding q r).hom ≫ (α_ p r q).inv ≫ tensorHom (braiding p r).hom (𝟙 q) :=
  congrArg₂ (homMk (p := p ⊗ (q ⊗ r)) (q := (r ⊗ p) ⊗ q))
    (show (α_ p.1 q.1 r.1).inv ≫ (β_ (p.1 ⊗ q.1) r.1).hom ≫ (α_ r.1 p.1 q.1).inv =
        (𝟙 p.1 ⊗ₘ (β_ q.1 r.1).hom) ≫ (α_ p.1 r.1 q.1).inv ≫ ((β_ p.1 r.1).hom ⊗ₘ 𝟙 q.1) by simp)
    (show (α_ p.2 q.2 r.2).inv ≫ (β_ (p.2 ⊗ q.2) r.2).hom ≫ (α_ r.2 p.2 q.2).inv =
        (𝟙 p.2 ⊗ₘ (β_ q.2 r.2).hom) ≫ (α_ p.2 r.2 q.2).inv ≫ ((β_ p.2 r.2).hom ⊗ₘ 𝟙 q.2) by simp)

/-- `K ⊗ₖ L` is braided by the factorwise braiding. -/
instance braidedCategory : BraidedCategory (LinearProduct k K L) where
  braiding := braiding
  braiding_naturality_right p _ _ t := braiding_naturality (𝟙 p) t
  braiding_naturality_left s r := braiding_naturality s (𝟙 r)
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

end Braided

section Completion

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product on the completion under finite direct sums of `K ⊗ₖ L`, for monoidal
`K` and `L`: the factorwise tensor product of `K ⊗ₖ L`, distributed over the summands.  The
product of the families `(p i)` and `(q j)` is the family `(p i ⊗ q j)` indexed by the pairs
`(i, j)`, the product of two matrices has the entries `s i i' ⊗ t j j'`, and the unit is the
one-member family of the unit `(𝟙, 𝟙)`. -/
noncomputable instance matMonoidalCategory : MonoidalCategory (Mat_ (LinearProduct k K L)) :=
  Mat_.instMonoidalCategory_canon

end Completion

end LinearProduct

/-- The completion `K ⊠ L` under finite direct sums of the `k`-linear product `K ⊗ₖ L`: its
objects are the finite families of pairs `(X i, Y i)`, regarded as formal direct sums, and
its morphisms are the matrices of morphisms of `K ⊗ₖ L`, composed by matrix multiplication
(Mathlib's `Mat_`). -/
abbrev DeligneProduct (k : Type w) [Field k] (K : Type u₁) [Category.{v} K] [Preadditive K]
    [Linear k K] (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L] :
    Type max 1 u₁ u₂ :=
  Mat_ (LinearProduct k K L)

namespace DeligneProduct

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- The Deligne tensor product `K ⊠ L` of two braided `k`-linear monoidal categories, as a
braided monoidal category.

The category `DeligneProduct k K L` is the completion under finite direct sums of the
`k`-linear product `K ⊗ₖ L`, whose objects are the pairs `(X, Y)`, whose morphism spaces are
`Hom(X, X') ⊗ₖ Hom(Y, Y')` and whose composition is factorwise; it needs `K` and `L` to be
`k`-linear only, with their morphisms in one universe.  Its tensor product, for monoidal `K` and `L` with bilinear tensor products,
is the factorwise one, `(X, Y) ⊗ (X', Y') = (X ⊗ X', Y ⊗ Y')` and
`(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`, with unit `(𝟙, 𝟙)` and factorwise constraints,
distributed over the summands.  The braiding defined here is
`c_{(X, Y), (X', Y')} = c_{X, X'} ⊗ c_{Y, Y'}` on the pairs, and on two families it is the
matrix with these entries from the member `(i, j)` to the member `(j, i)` and zero elsewhere.

See more: muger-subfactors-categories-ii p.5
See more: muger-subfactors-categories-ii p.6
Convention: Müger's completion under finite direct sums, with no idempotent completion; the braiding is the factorwise one `c ⊗ c`, with no reversal in either factor. -/
noncomputable instance braidedCategory : BraidedCategory (DeligneProduct k K L) :=
  Mat_.instBraidedCategory_canon

end DeligneProduct

end TensorCat
