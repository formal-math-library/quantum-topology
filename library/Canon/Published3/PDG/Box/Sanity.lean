import Canon.Published3.PDG.Box

/-!
# Tests of the exterior tensor product of p-DG modules as a bifunctor

* The value at two modules is `M ⊠ N`, and the values at morphisms are made of the `f ⊠ g`.
* The tensor of elements of degrees `i` and `j` has degree `i + j` in the value.
-/

namespace Published3.PDG

open CategoryTheory
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  {M M' : PDG.Mod A} {N N' : PDG.Mod B}

/-- Property. The bifunctor sends the morphisms `f` and `g` to `f ⊠ g`, in either order. -/
theorem box_map_comp (f : M ⟶ M') (g : N ⟶ N') :
    ((box A B).map f).app N ≫ ((box A B).obj M').map g = boxMap f g ∧
      ((box A B).obj M).map g ≫ ((box A B).map f).app N' = boxMap f g :=
  ⟨(boxMap_comp f (𝟙 M') (𝟙 N) g).symm, (boxMap_comp (𝟙 M) f g (𝟙 N')).symm⟩

/-- Property. In the value at `M` and `N` the tensor of an element of degree `i` and an element of
degree `j` has the degree `i + j`, and its differential is `∂ m ⊗ n + m ⊗ ∂ n`. -/
theorem tmul_mem_box_obj {i j : ℤ} {m : M.carrier} {n : N.carrier} (hm : m ∈ M.grading i)
    (hn : n ∈ N.grading j) :
    (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ (((box A B).obj M).obj N).grading (i + j) ∧
      (((box A B).obj M).obj N).d (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) =
        (M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n : M.carrier ⊗[k] N.carrier) :=
  ⟨Submodule.tmul_mem_tensorGrading hm hn, rfl⟩

/-- Property. For a fixed `N` the functor sends a morphism `f` to `f ⊠ 𝟙`, and for a fixed `M` it
sends `g` to `𝟙 ⊠ g`. -/
theorem box_map_eq (f : M ⟶ M') (g : N ⟶ N') :
    ((box A B).flip.obj N).map f = boxMap f (𝟙 N) ∧ ((box A B).obj M).map g = boxMap (𝟙 M) g :=
  ⟨rfl, rfl⟩

end Published3.PDG
