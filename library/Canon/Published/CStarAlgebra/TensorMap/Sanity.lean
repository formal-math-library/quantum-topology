import Canon.Published.CStarAlgebra.TensorMap

/-!
# Tests for the tensor product of two `*`-homomorphisms

* The map `f ⊗ g` sends `a ⊗ b` to `f a ⊗ g b`, and it is the only bounded linear map that does.
* Tensor products of identities are identities, and tensor products of composites are composites.
* The map `id ⊗ g` is `CStarMinTensor.mapRight`.
* For the first projection `g : ℂ × ℂ → ℂ` the map `id ⊗ g` sends `1 ⊗ (1, 0)` to `1`.
-/

namespace Published.CStarAlgebra.TensorMapSanity

open CStarMinTensor
open scoped _root_.CStarAlgebra

universe u

variable {A A' A'' B B' B'' : Type u} [CStarAlgebra A] [CStarAlgebra A'] [CStarAlgebra A'']
  [CStarAlgebra B] [CStarAlgebra B'] [CStarAlgebra B'']

/-- The value `(f ⊗ g) (a ⊗ b) = f a ⊗ g b`. -/
theorem tensorMap_tmul (f : A →⋆ₐ[ℂ] A') (g : B →⋆ₐ[ℂ] B') (a : A) (b : B) :
    tensorMap f g (tmul a b) = tmul (f a) (g b) := by
  change swap B' A' (mapRight B' f (swap A B' (mapRight A g (tmul a b)))) = _
  rw [mapRight_tmul, swap_tmul, mapRight_tmul, swap_tmul]

/-- A bounded linear map is `f ⊗ g` exactly when it sends every `a ⊗ b` to `f a ⊗ g b`. -/
theorem forall_eq_tensorMap_iff (f : A →⋆ₐ[ℂ] A') (g : B →⋆ₐ[ℂ] B')
    (T : CStarMinTensor A B →L[ℂ] CStarMinTensor A' B') :
    (∀ x, T x = tensorMap f g x) ↔ ∀ a b, T (tmul a b) = tmul (f a) (g b) := by
  refine ⟨fun h a b => (h _).trans (tensorMap_tmul f g a b), fun h x => ?_⟩
  let T' : CStarMinTensor A B →L[ℂ] CStarMinTensor A' B' :=
    ⟨(tensorMap f g).toAlgHom.toLinearMap, map_continuous (tensorMap f g)⟩
  exact DFunLike.congr_fun (clm_ext fun a b => (h a b).trans (tensorMap_tmul f g a b).symm :
    T = T') x

/-- A unital `*`-homomorphism is `f ⊗ g` exactly when it sends every `a ⊗ b` to `f a ⊗ g b`. -/
theorem eq_tensorMap_iff (f : A →⋆ₐ[ℂ] A') (g : B →⋆ₐ[ℂ] B')
    (T : CStarMinTensor A B →⋆ₐ[ℂ] CStarMinTensor A' B') :
    T = tensorMap f g ↔ ∀ a b, T (tmul a b) = tmul (f a) (g b) :=
  DFunLike.ext_iff.trans
    (forall_eq_tensorMap_iff f g ⟨T.toAlgHom.toLinearMap, map_continuous T⟩)

/-- The tensor product of two identities is the identity. -/
theorem tensorMap_id :
    tensorMap (StarAlgHom.id ℂ A) (StarAlgHom.id ℂ B) = StarAlgHom.id ℂ _ :=
  ((eq_tensorMap_iff _ _ _).2 fun _ _ => rfl).symm

/-- The tensor product of two composites is the composite of the tensor products. -/
theorem tensorMap_comp (f : A →⋆ₐ[ℂ] A') (f' : A' →⋆ₐ[ℂ] A'') (g : B →⋆ₐ[ℂ] B')
    (g' : B' →⋆ₐ[ℂ] B'') :
    tensorMap (f'.comp f) (g'.comp g) = (tensorMap f' g').comp (tensorMap f g) :=
  ((eq_tensorMap_iff _ _ _).2 fun a b => by
    rw [StarAlgHom.comp_apply, tensorMap_tmul, tensorMap_tmul]
    rfl).symm

/-- With the identity as first factor the map is `CStarMinTensor.mapRight`. -/
theorem tensorMap_id_left (g : B →⋆ₐ[ℂ] B') :
    tensorMap (StarAlgHom.id ℂ A) g = mapRight A g :=
  ((eq_tensorMap_iff _ _ _).2 fun a b => mapRight_tmul A g a b).symm

/-- The first projection `g : ℂ × ℂ → ℂ` is not injective, and `id ⊗ g` sends `1 ⊗ (1, 0)` to
`1`. -/
theorem tensorMap_fst :
    tensorMap (StarAlgHom.id ℂ ℂ) (StarAlgHom.fst ℂ ℂ ℂ) (tmul 1 (1, 0)) = 1 := by
  rw [tensorMap_tmul]
  rfl

end Published.CStarAlgebra.TensorMapSanity
