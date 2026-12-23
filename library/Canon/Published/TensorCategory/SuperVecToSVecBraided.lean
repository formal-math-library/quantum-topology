import Canon.Lemmas.Links.TensorCat.GradedToSVec
import Canon.Published.TensorCategory.GradedToSVecMonoidal
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.SuperVec

/-!
# Super vector spaces as graded spaces and as representations

The category of super vector spaces has two standard forms: the `ℤ/2`-graded vector spaces with the
Koszul sign in the braiding, and the representations of the group `ℤ/2` with the braiding twisted by
the generator. A braided tensor functor identifies the first with the second form.

## Main definition

* `Published.TensorCategory.superVecToSVec`: the braided tensor functor from `SuperVec ℂ` to `SVec`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- The parity involution of a graded space, on coordinate vectors: it is `-1` on the odd basis
vectors. -/
def parityMap (X : VecG ℂ ω) : (X.ι → ℂ) →ₗ[ℂ] (X.ι → ℂ) :=
  (SVec.Rep.parity (degreeRep X)).hom.hom.hom

theorem parityMap_apply (X : VecG ℂ ω) (x : X.ι → ℂ) (i : X.ι) :
    parityMap X x i = (VecG.zsign ℂ (X.deg i).toAdd : ℂ) * x i := by
  change (VecG.zsign ℂ (1 * (X.deg i).toAdd) : ℂ) * x i = _
  rw [one_mul]

/-- The braiding of the representations on a tensor of coordinate vectors, in terms of the two
parity involutions. -/
theorem braiding_degreeRep (X Y : VecG ℂ ω) (x : X.ι → ℂ) (y : Y.ι → ℂ) :
    (SVec.Rep.braiding (degreeRep X) (degreeRep Y)).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) =
      (2⁻¹ : ℂ) • (y ⊗ₜ[ℂ] x + y ⊗ₜ[ℂ] parityMap X x + parityMap Y y ⊗ₜ[ℂ] x -
        parityMap Y y ⊗ₜ[ℂ] parityMap X x) := by
  change TensorProduct.comm ℂ (X.ι → ℂ) (Y.ι → ℂ)
    ((2⁻¹ : ℂ) • (x ⊗ₜ[ℂ] y + parityMap X x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] parityMap Y y -
        parityMap X x ⊗ₜ[ℂ] parityMap Y y)) = _
  simp only [map_smul, map_sub, map_add, TensorProduct.comm_tmul]

/-- The Koszul sign in terms of the signs of the two parities. -/
theorem zsign_mul_eq (a b : ZMod 2) :
    (VecG.zsign ℂ (a * b) : ℂ) = 2⁻¹ * (1 + VecG.zsign ℂ a + VecG.zsign ℂ b -
      VecG.zsign ℂ b * VecG.zsign ℂ a) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [VecG.zsign_zero, VecG.zsign_one]

/-- The two braidings agree on a tensor of coordinate vectors. -/
theorem vecMul_braidingIso (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))
    (x : X.ι → ℂ) (y : Y.ι → ℂ) :
    Matrix.vecMul (tensorCoordinates ℂ X.ι Y.ι (x ⊗ₜ y)) (VecG.mat (β_ X Y).hom) =
      tensorCoordinates ℂ Y.ι X.ι
        ((SVec.Rep.braiding (degreeRep X) (degreeRep Y)).hom.hom.hom.hom (x ⊗ₜ[ℂ] y)) := by
  funext p
  refine (vecMul_mono (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
    (VecG.degPreserving_prodComm X Y) _ (tensorCoordinates ℂ X.ι Y.ι (x ⊗ₜ y)) p).trans ?_
  rw [braiding_degreeRep, tensorCoordinates_tmul]
  simp only [map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    tensorCoordinates_tmul, parityMap_apply, smul_eq_mul]
  change x p.2 * y p.1 * (VecG.zsign ℂ ((X.deg p.2).toAdd * (Y.deg p.1).toAdd) : ℂ) = _
  rw [zsign_mul_eq]
  ring

/-- The functor `gradedToSVec` is an equivalence of categories. -/
instance : (gradedToSVec ω).IsEquivalence :=
  Functor.isEquivalence_of_iso (Links.GradedToSVec.iso ω)

/-- The functor `gradedToSVec` is additive. -/
instance : (gradedToSVec ω).Additive :=
  Functor.additive_of_iso (Links.GradedToSVec.iso ω)

/-- The functor `gradedToSVec` is linear. -/
instance : (gradedToSVec ω).Linear ℂ :=
  Functor.linear_of_iso ℂ (Links.GradedToSVec.iso ω)

/-- The identification of the two forms `SuperVec ℂ` and `SVec` of the symmetric tensor category of
super vector spaces. It is an equivalence of braided tensor categories, from the `ℤ/2`-graded
complex vector spaces, with the Koszul sign in the braiding, to the representations of the group
`ℤ/2`, on which the generator of the group acts by `1` on the even and by `-1` on the odd part. The
first component is the functor `gradedToSVec`. The second one is its braided structure: the
isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` of `gradedToSVecMonoidal`, which send the tensor of two basis
vectors to their pair, and the proof that they take the one braiding to the other. The third one is
the proof that this braided functor is linear and an equivalence of categories.

See more: egno-tensor-categories p.308; lan-kong-wen-modular-extensions p.12 -/
def superVecToSVec :
    (F : (SuperVec ℂ).1 ⥤ SVec.1) ×' (_ : F.Braided) ×' IsBraidedEquivalence ℂ F :=
  let F := gradedToSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
  let b : F.Braided :=
    { gradedToSVecMonoidal (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) rfl with
      braided := fun X Y =>
        Action.Hom.ext <| FGModuleCat.hom_ext <| TensorProduct.ext' <| vecMul_braidingIso X Y }
  have h : IsBraidedEquivalence ℂ F := ⟨IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  ⟨F, b, h⟩

end Published.TensorCategory

end
