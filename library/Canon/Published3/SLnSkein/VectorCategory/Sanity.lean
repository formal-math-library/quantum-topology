/-
Tests for the category of the vector representation of quantum sl_n.
-/
import Canon.Lemmas.Links3.SLnSkein.StrandBraiding
import Canon.Lemmas.Links3.SLnSkein.VectorDimension
import Canon.Lemmas.VerlindeSL.SkeinRelations
import Canon.Published3.SLnSkein.VectorCategory

/-!
# Tests for the category of the vector representation

* `dual_mem`: the dual of the vector comodule by its coefficients.
* `dimension`, `trivial_not_mem`: the objects have the dimensions `n^m`, and not all comodules are
  objects.
* `full`: all maps of comodules are morphisms.
* `braiding`, `skein`: the braiding of two strands and the skein relation.
* `inverse_braiding`: the inverse of the braiding is a crossing.
* `braiding_apply`: the braiding of any two objects is the inverse of the braiding by the r-form.
* `ribbon`: the twist makes the category a ribbon category.
* `twist_value`, `twist_value_dual`: the value `(-1)^(n-1) q^((1-n²)/n)`.
* `circle`: the dimension of a strand is `(-1)^(n-1) [n]`.
-/

namespace Published3.SLnVector.VectorCategorySanity

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod VectorCat

/-- The comodule with the coefficients `S(x_ji)`, a dual of the vector comodule, is an object. -/
theorem dual_mem (v : ℂˣ) (n : ℕ) : IsStrandProduct v n (ofMatrix
    (fun i j => HopfAlgebra.antipode ℂ (OqSL.x (q := v ^ (2 * n)) j i))
    (VerlindeSL.isComatrix_x (n := n)).transpose_antipode) :=
  have hx := VerlindeSL.isComatrix_x (q := v ^ (2 * n)) (n := n)
  .dual (exactPairingOfMatrix _ _ hx hx.transpose_antipode hx.sum_mul_antipode hx.sum_antipode_mul)

/-- The dimension of an object is a power of `n`. -/
theorem dimension (v : ℂˣ) (n : ℕ) (X : VectorCat v n) :
    ∃ m, Module.finrank ℂ X.obj = n ^ m :=
  exists_finrank X

/-- The trivial comodule of dimension `3` is not a tensor product of copies of the vector comodule
of quantum `SL_2` and of its duals. -/
theorem trivial_not_mem (v : ℂˣ) (X : FDComod ℂ (OqSL ℂ (v ^ (2 * 2)) 2).1)
    (h : Module.finrank ℂ X = 3) : ¬ IsStrandProduct v 2 X := by
  intro hX
  obtain ⟨m, hm⟩ := exists_finrank (⟨X, hX⟩ : VectorCat v 2)
  rw [show Module.finrank ℂ (⟨X, hX⟩ : VectorCat v 2).obj = 3 from h] at hm
  rcases m with _ | m
  · norm_num at hm
  · rw [pow_succ] at hm
    omega

/-- Every map of comodules between objects is a morphism. -/
theorem full (v : ℂˣ) (n : ℕ) (X Y : VectorCat v n) (f : X.obj ⟶ Y.obj) :
    ∃ g : X ⟶ Y, g.hom = f :=
  ⟨ObjectProperty.homMk f, rfl⟩

/-- The braiding of two strands: `e_a ⊗ e_a` goes to `q^(1/n) q⁻¹ e_a ⊗ e_a`, and `e_a ⊗ e_b` to
`q^(1/n) e_b ⊗ e_a` for `b < a` and to `q^(1/n) (e_b ⊗ e_a + (q⁻¹ - q) e_a ⊗ e_b)` for `a < b`. -/
theorem braiding (v : ℂˣ) (n : ℕ) (a b : Fin n) :
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).hom.hom
      ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      ((v ^ 2 : ℂˣ) : ℂ) •
        if a = b then (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) •
          ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ))
        else (Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ) +
          if a < b then ((((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) - ((v ^ (2 * n) : ℂˣ) : ℂ)) •
            ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) else 0 :=
  braiding_strand_basis v n a b

/-- The inverse of the braiding of two strands is the crossing of the vector representation, whose
factors are numbered in the opposite order. -/
theorem inverse_braiding (v : ℂˣ) (n : ℕ) (b : Bool) (i j : Fin n) :
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).inv.hom
      ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      ∑ x : Fin n × Fin n, (crossing v n b b : Matrix _ _ ℂ) x (j, i) •
        ((Pi.single x.2 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single x.1 1 : Fin n → ℂ)) :=
  braiding_inv_strand v n b i j

/-- The braiding of `X` and `Y` undoes the map that sends a tensor `y ⊗ x` of basis vectors to
`∑ x₀ ⊗ y₀ r(y₁, x₁)`, with the values of the r-form `r` on the coefficients. -/
theorem braiding_apply (v : ℂˣ) (n : ℕ) (X Y : VectorCat v n) {d e : ℕ}
    (b : Module.Basis (Fin d) ℂ X.obj) (c : Module.Basis (Fin e) ℂ Y.obj) (i : Fin d) (j : Fin e) :
    FDComod.Hom.toLinearMap (β_ X Y).hom.hom (∑ k, ∑ l,
      (OqSL.rForm (scale_pow_mul v n)).form (coeff X.obj b k i) (coeff Y.obj c l j) •
        (b k ⊗ₜ[ℂ] c l)) = c j ⊗ₜ[ℂ] b i := by
  rw [← RForm.braidMap_basis]
  exact LinearMap.congr_fun (congrArg (fun h => FDComod.Hom.toLinearMap h.hom)
    (β_ X Y).inv_hom_id) (c j ⊗ₜ[ℂ] b i)

/-- The skein relation `q^(1/n) c⁻¹ - q^(-1/n) c = q - q⁻¹` for the braiding `c` of two strands. -/
theorem skein (v : ℂˣ) (n : ℕ) :
    ((v ^ 2 : ℂˣ) : ℂ) • (β_ (strand v n) (strand v n)).inv -
        (((v ^ 2)⁻¹ : ℂˣ) : ℂ) • (β_ (strand v n) (strand v n)).hom =
      (((v ^ (2 * n) : ℂˣ) : ℂ) - (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ)) •
        𝟙 (strand v n ⊗ strand v n) := by
  have h := VerlindeSL.crossing_vectorComodule (x := (v ^ 2)⁻¹) (scale_pow_mul v n)
  rw [inv_inv, sub_eq_zero] at h
  have h' := congrArg InducedCategory.Hom.hom h
  exact ObjectProperty.hom_ext _ h'

/-- The category is a ribbon category. -/
theorem ribbon (v : ℂˣ) (n : ℕ) : TensorCat.IsRibbon (VectorCat.twist v n) :=
  isRibbon_twist

/-- The twist of the vector comodule. -/
theorem twist_value (v : ℂˣ) (n : ℕ) [NeZero n] : (VectorCat.twist v n).hom.app (strand v n) =
    ((-1) ^ (n - 1) * ((v : ℂ) ^ (2 * (n ^ 2 - 1)))⁻¹) • 𝟙 (strand v n) := by
  rw [twist_strand, SLnVector.twist]
  simp [mul_comm, ← inv_pow]

/-- The twist of the dual of the vector comodule. -/
theorem twist_value_dual (v : ℂˣ) (n : ℕ) [NeZero n] :
    (VectorCat.twist v n).hom.app ((strand v n)ᘁ : VectorCat v n) =
      ((-1) ^ (n - 1) * ((v : ℂ) ^ (2 * (n ^ 2 - 1)))⁻¹) • 𝟙 _ := by
  rw [twist_rightDual_strand, SLnVector.twist]
  simp [mul_comm, ← inv_pow]

/-- The dimension of a strand, that is the value of a circle, is `(-1)^(n-1) [n]`. -/
theorem circle (v : ℂˣ) (n : ℕ) : TensorCat.ribbonDim (VectorCat.twist v n) (strand v n) =
    ((-1) ^ (n - 1) * ∑ i : Fin n, ((v ^ (2 * n) : ℂˣ) : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) •
      𝟙 (𝟙_ (VectorCat v n)) :=
  ribbonDim_strand v n

end Published3.SLnVector.VectorCategorySanity
