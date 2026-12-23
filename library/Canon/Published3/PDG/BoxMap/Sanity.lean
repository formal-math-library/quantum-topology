import Canon.Lemmas.PDG.Fixture
import Canon.Published3.PDG.BoxMap

/-!
# Tests of the exterior tensor product of morphisms of p-DG modules

* The morphism `f ⊠ g` is the one with `m ⊗ n ↦ f m ⊗ g n`.
* The product of identities is the identity, and that of composites is the composite.
* It vanishes with `f`, and over the field with two elements the product of identities does not.
-/

namespace Published3.PDG

open CategoryTheory
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  {M M' : PDG.Mod A} {N N' : PDG.Mod B}

/-- Property. The morphism `f ⊠ g` sends `m ⊗ n` to `f m ⊗ g n`. -/
theorem boxMap_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M.carrier) (n : N.carrier) :
    (boxMap f g).toLinearMap (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) =
      (f.toLinearMap m ⊗ₜ[k] g.toLinearMap n : M'.carrier ⊗[k] N'.carrier) :=
  rfl

/-- Property. No other morphism has these values on the tensors `m ⊗ n`. -/
theorem eq_boxMap (f : M ⟶ M') (g : N ⟶ N') (φ : M.box N ⟶ M'.box N')
    (h : ∀ (m : M.carrier) (n : N.carrier),
      φ.toLinearMap (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) =
        (f.toLinearMap m ⊗ₜ[k] g.toLinearMap n : M'.carrier ⊗[k] N'.carrier)) : φ = boxMap f g := by
  refine PDG.Mod.Hom.ext (LinearMap.ext fun t => ?_)
  have h1 : φ.toLinearMap.restrictScalars k = TensorProduct.map (f.toLinearMap.restrictScalars k)
      (g.toLinearMap.restrictScalars k) := TensorProduct.ext' h
  exact LinearMap.congr_fun h1 t

/-- Property. The exterior tensor product of identities is the identity. -/
theorem id_eq_boxMap (M : PDG.Mod A) (N : PDG.Mod B) : 𝟙 (M.box N) = boxMap (𝟙 M) (𝟙 N) :=
  eq_boxMap _ _ _ fun _ _ => rfl

/-- Property. The exterior tensor product of composites is the composite of the products. -/
theorem boxMap_comp_boxMap {M'' : PDG.Mod A} {N'' : PDG.Mod B} (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') : boxMap f g ≫ boxMap f' g' = boxMap (f ≫ f') (g ≫ g') :=
  eq_boxMap _ _ _ fun _ _ => rfl

/-- Degenerate case. The exterior tensor product with a morphism that is zero is zero. -/
theorem boxMap_zero (f : M ⟶ M') (g : N ⟶ N') (hf : ∀ m, f.toLinearMap m = 0)
    (t : (M.box N).carrier) : (boxMap f g).toLinearMap t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul m n =>
    exact (congrArg (· ⊗ₜ[k] g.toLinearMap n) (hf m)).trans (TensorProduct.zero_tmul _ _)
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))

section Fixture

open PDG.Fixture

/-- Value. Let `M` be the complex `𝔽₂` in degree `0`. The product of its identity and its zero
endomorphism, and that of the identity with itself, send `1 ⊗ 1` to `0` and to `1 ⊗ 1 ≠ 0`. -/
theorem boxMap_point (z : pointMod ⟶ pointMod) (hz : z.toLinearMap = 0) :
    (boxMap (𝟙 pointMod) z).toLinearMap ((1 : K) ⊗ₜ[K] (1 : K)) = (0 : K ⊗[K] K) ∧
      (boxMap (𝟙 pointMod) (𝟙 pointMod)).toLinearMap ((1 : K) ⊗ₜ[K] (1 : K)) =
        (1 : K) ⊗ₜ[K] (1 : K) ∧ (1 : K) ⊗ₜ[K] (1 : K) ≠ 0 := by
  refine ⟨?_, rfl, fun h => ?_⟩
  · exact (congrArg ((1 : K) ⊗ₜ[K] ·) (LinearMap.congr_fun hz (1 : K))).trans
      (TensorProduct.tmul_zero K (1 : K))
  · simpa using congrArg (TensorProduct.lid K K) h

end Fixture

end Published3.PDG
