/-
Tests for the vertex of a web as a morphism.
-/
import Canon.Lemmas.Links3.SLnSkein.StrandBraiding
import Canon.Published3.SLnSkein.VertexMorphism

/-!
# Tests for the vertex as a morphism

* `apply_one`: the image of `1`.
* `two_valent`: the vertex of valency two.
* `braid`: braiding two neighbouring legs multiplies the vertex by `-q^(1+1/n)`.
* `ne_zero`: the morphism is not zero.
-/

namespace Published3.SLnVector.VertexMorphismSanity

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod VectorCat

/-- The image of `1` is `a ∑_σ (-q)^ℓ(σ) e_σ(n-1) ⊗ (⋯ ⊗ (e_σ(0) ⊗ 1))`. -/
theorem apply_one (v : ℂˣ) (n : ℕ) : FDComod.Hom.toLinearMap (vertex v n).hom (1 : ℂ) =
    (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : ℂˣ) : ℂ) • ∑ σ : Equiv.Perm (Fin n),
      (-((v ^ (2 * n) : ℂˣ) : ℂ)) ^ Garside.Perm.invCount σ •
        strandWord v n n fun k => σ k.rev :=
  (one_smul ℂ _).trans (ofTensor_vertexTensor_eq_sum v n)

/-- The vertex of valency two sends `1` to `v^(-5) (e_1 ⊗ e_0 - q e_0 ⊗ e_1)`, with `q = v^4`. -/
theorem two_valent (v : ℂˣ) : FDComod.Hom.toLinearMap (vertex v 2).hom (1 : ℂ) =
    (((v ^ 5)⁻¹ : ℂˣ) : ℂ) •
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
        (-(v : ℂ) ^ 4) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
          (1 : ℂ)))) :=
  (one_smul ℂ _).trans (ofTensor_vertexTensor_two v)

/-- Braiding two neighbouring legs multiplies the vertex by `-q^(1+1/n)`. -/
theorem braid (v : ℂˣ) (m : ℕ) (i : Fin m) :
    vertex v (m + 1) ≫ (BraidRep.gen (strand v (m + 1)) m i).hom =
      (-(((v ^ 2 : ℂˣ) : ℂ) * ((v ^ (2 * (m + 1)) : ℂˣ) : ℂ))) • vertex v (m + 1) := by
  let e : BraidRep.tensorPow (strand v (m + 1)) (m + 1) ≅ BraidRep.tensorPow _ (m + 1) :=
    BraidRep.gen (strand v (m + 1)) m i
  have h : vertex v (m + 1) ≫ e.inv =
      (-((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * (((v ^ (2 * (m + 1)))⁻¹ : ℂˣ) : ℂ))) • vertex v (m + 1) := by
    refine ObjectProperty.hom_ext _ (FDComod.hom_ext (LinearMap.ext_ring ?_))
    change FDComod.Hom.toLinearMap e.inv.hom
      ((1 : ℂ) • ofTensor v (m + 1) (m + 1) (vertexTensor v (m + 1))) =
        (-((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * (((v ^ (2 * (m + 1)))⁻¹ : ℂˣ) : ℂ))) •
          ((1 : ℂ) • ofTensor v (m + 1) (m + 1) (vertexTensor v (m + 1)))
    rw [one_smul]
    exact gen_inv_ofTensor_vertexTensor v m i
  have h2 : (-(((v ^ 2 : ℂˣ) : ℂ) * ((v ^ (2 * (m + 1)) : ℂˣ) : ℂ))) *
      (-((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * (((v ^ (2 * (m + 1)))⁻¹ : ℂˣ) : ℂ))) = 1 := by
    rw [neg_mul_neg, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← mul_inv,
      mul_inv_cancel, Units.val_one]
  change vertex v (m + 1) ≫ e.hom = _
  rw [← cancel_mono e.inv, Category.assoc, Iso.hom_inv_id, Linear.smul_comp, h, smul_smul, h2,
    one_smul, Category.comp_id]

/-- The vertex is not zero. -/
theorem ne_zero (v : ℂˣ) (n : ℕ) : vertex v n ≠ 0 := fun h =>
  ofTensor_vertexTensor_ne_zero v n <| (one_smul ℂ _).symm.trans
    (congrArg (fun f => FDComod.Hom.toLinearMap f.hom (1 : ℂ)) h)

end Published3.SLnVector.VertexMorphismSanity
