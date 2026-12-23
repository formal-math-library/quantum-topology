import Canon.Published.TensorCategory.ForgetGradingTensor

/-!
# The forgetful functor from graded vector spaces as a fibre functor

For the trivial 3-cocycle `ω = 1` the forgetful functor from the category `Vec_G` of `G`-graded
vector spaces to vector spaces is monoidal, that is, a fibre functor.

## Main definition

* `Published.TensorCategory.forgetGradingMonoidal`: the monoidal structure on the forgetful functor.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The linear map of a monomial morphism: the coordinate of the image of `v` at `j` is the
coordinate of `v` at the preimage of `j`, times the scalar there. -/
theorem vecMul_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e)
    (s v : X.ι → k) (j : Y.ι) :
    Matrix.vecMul v (VecG.mat (VecG.mono e he s)) j = v (e.symm j) * s (e.symm j) := by
  change ∑ i, v i * VecG.mat (VecG.mono e he s) i j = _
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [VecG.mat_mono_apply, if_pos (e.apply_symm_apply j)]
  · intro i _ hi
    rw [VecG.mat_mono_apply, if_neg fun h => hi (by rw [← h, e.symm_apply_apply]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The forgetful functor `F` from `Vec_G` to vector spaces is monoidal, and so it is a fibre
functor: for the trivial 3-cocycle `ω = 1` the isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` of
`forgetGradingTensor` and the isomorphism `k ≅ F 𝟙` that sends a scalar to the constant function on
the one basis vector of the unit object are compatible with the associators and the unitors.

See more: egno-tensor-categories p.108 -/
@[instance_reducible]
def forgetGradingMonoidal (h : ω = 1) : (forgetGrading k ω).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (LinearEquiv.funUnique PUnit k k).symm.toFGModuleCatIso
      μIso := fun X Y => (forgetGradingTensor ω).app (X, Y)
      μIso_hom_natural_left := fun {X Y} f Z => by
        have := (forgetGradingTensor ω).hom.naturality (X := (X, Z)) (Y := (Y, Z)) (f, 𝟙 Z)
        simpa using this
      μIso_hom_natural_right := fun {X Y} Z f => by
        have := (forgetGradingTensor ω).hom.naturality (X := (Z, X)) (Y := (Z, Y)) (𝟙 Z, f)
        simpa using this
      associativity := fun X Y Z => FGModuleCat.hom_ext <| TensorProduct.ext_threefold
        fun (x : X.ι → k) (y : Y.ι → k) (z : Z.ι → k) => funext fun p => by
          subst h
          refine (vecMul_mono (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z) (Equiv.prodAssoc X.ι Y.ι Z.ι)
            (VecG.degPreserving_prodAssoc X Y Z) _ (tensorCoordinates k (X.ι × Y.ι) Z.ι
              (tensorCoordinates k X.ι Y.ι (x ⊗ₜ y) ⊗ₜ z)) p).trans ?_
          refine Eq.trans ?_
            (tensorCoordinates_tmul k x (tensorCoordinates k Y.ι Z.ι (y ⊗ₜ z)) p).symm
          rw [tensorCoordinates_tmul, tensorCoordinates_tmul, tensorCoordinates_tmul]
          exact (mul_one _).trans (mul_assoc _ _ _)
      left_unitality := fun X => FGModuleCat.hom_ext <| TensorProduct.ext'
        fun (c : k) (x : X.ι → k) => funext fun i => by
          subst h
          refine Eq.trans ?_ (vecMul_mono (X := 𝟙_ _ ⊗ X) (Y := X) (Equiv.punitProd X.ι)
            (VecG.degPreserving_punitProd X) _
            (tensorCoordinates k PUnit X.ι ((fun _ => c) ⊗ₜ x)) i).symm
          rw [tensorCoordinates_tmul]
          exact (mul_one _).symm
      right_unitality := fun X => FGModuleCat.hom_ext <| TensorProduct.ext'
        fun (x : X.ι → k) (c : k) => funext fun i => by
          subst h
          refine Eq.trans ?_ (vecMul_mono (X := X ⊗ 𝟙_ _) (Y := X) (Equiv.prodPUnit X.ι)
            (VecG.degPreserving_prodPUnit X) _
            (tensorCoordinates k X.ι PUnit (x ⊗ₜ (fun _ => c))) i).symm
          rw [tensorCoordinates_tmul]
          exact (mul_comm c (x i)).trans (mul_one _).symm }

end Published.TensorCategory

end
