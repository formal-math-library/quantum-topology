import Canon.Published3.TensorCat.SixjProductMap
import Canon.Lemmas.Links3.TensorCat.SixjProduct

/-!
# Tests for the tensor product of morphisms

* `Values`: the product on pure tensors, by which it is determined.
* `Functor`: the product preserves identities and composition and is bilinear.
-/

namespace Published3.SixjProductMapSanity

universe u w

open CategoryTheory TensorProduct SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

section Values

/-- The tensor product of two morphisms sends `x ⊗ y` in the summand of a splitting to
`f x ⊗ g y` in the summand of the same splitting. -/
theorem tensorHom_split {A A' B B' : D.Cat} (f : A ⟶ A') (g : B ⟶ B') {a b c : M}
    (ξ : D.V a b c) (x : A.space a) (y : B.space b) :
    tensorHom f g c (split ξ (x ⊗ₜ y)) = split ξ (f a x ⊗ₜ g b y) :=
  DirectSum.lmap_lof ..

end Values

section Functor

/-- The tensor product preserves identities. -/
theorem tensorHom_id (A B : D.Cat) : tensorHom (𝟙 A) (𝟙 B) = 𝟙 (tensorObj A B) :=
  funext fun _ => split_ext fun _ _ ξ x y => tensorHom_split (𝟙 A) (𝟙 B) ξ x y

/-- The tensor product preserves composition. -/
theorem tensorHom_comp {A A' A'' B B' B'' : D.Cat} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') : tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') :=
  funext fun c => split_ext fun a b ξ x y => by
    change tensorHom f' g' c (tensorHom f g c (split ξ (x ⊗ₜ y))) = _
    rw [tensorHom_split, tensorHom_split, tensorHom_split]
    rfl

/-- The tensor product is additive in the first morphism. -/
theorem tensorHom_add_left {A A' B B' : D.Cat} (f f' : A ⟶ A') (g : B ⟶ B') :
    tensorHom (fun a => f a + f' a : A ⟶ A') g = fun c => tensorHom f g c + tensorHom f' g c :=
  funext fun c => split_ext fun a b ξ x y => by
    rw [LinearMap.add_apply, tensorHom_split, tensorHom_split, tensorHom_split, ← map_add,
      ← TensorProduct.add_tmul]
    rfl

/-- The tensor product is additive in the second morphism. -/
theorem tensorHom_add_right {A A' B B' : D.Cat} (f : A ⟶ A') (g g' : B ⟶ B') :
    tensorHom f (fun b => g b + g' b : B ⟶ B') = fun c => tensorHom f g c + tensorHom f g' c :=
  funext fun c => split_ext fun a b ξ x y => by
    rw [LinearMap.add_apply, tensorHom_split, tensorHom_split, tensorHom_split, ← map_add,
      ← TensorProduct.tmul_add]
    rfl

end Functor

end Published3.SixjProductMapSanity
