import Canon.GroupTheory.Perfect
import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Quaternion
import Canon.AlgebraicTopology.OrthogonalSpace.MonoidValued

open scoped TensorProduct InnerProductSpace Quaternion Matrix

/-- A *class function* on a group `G` with values in `k` is a function `χ : G → k` invariant under
conjugation, `χ (h * g * h⁻¹) = χ g`; class functions form a subalgebra of `G → k`. The character
of a representation is an example.
See more: Lurie, Elliptic cohomology III: tempered cohomology, §1.1, unnumbered (p. 3, prose).
Catalogue: ht-def-class-function. -/
def classFunctions (G : Type*) [Group G] (k : Type*) [CommSemiring k] : Subalgebra k (G → k) where
  carrier := {χ | ∀ g h : G, χ (h * g * h⁻¹) = χ g}
  mul_mem' {a b} ha hb g h := by simp only [Pi.mul_apply, ha g h, hb g h]
  add_mem' {a b} ha hb g h := by simp only [Pi.add_apply, ha g h, hb g h]
  algebraMap_mem' r g h := rfl

namespace Representation

/-- The three *Frobenius–Schur types* of an irreducible real representation.
See more: Schwede, Global homotopy theory, p. 135, prose (within Example 2.3.6).
Catalogue: ht-def-real-complex-and-quaternionic-type-of-an-irreducible-represe. -/
inductive FrobeniusSchurType where
  /-- Real type: the intertwining endomorphisms form `ℝ`. -/
  | real
  /-- Complex type: the intertwining endomorphisms form `ℂ`. -/
  | complex
  /-- Quaternionic type: the intertwining endomorphisms form `ℍ`. -/
  | quaternionic
  deriving DecidableEq

/-- An irreducible real representation `ρ` *is of real, complex or quaternionic type* if the
`ℝ`-algebra `Hom^G_ℝ(ρ, ρ)` of intertwining endomorphisms is isomorphic to `ℝ`, `ℂ` or `ℍ`
respectively (by Schur's lemma and Frobenius' theorem exactly one holds when `ρ` is
finite-dimensional).
See more: Schwede, Global homotopy theory, p. 135, prose (within Example 2.3.6).
Catalogue: ht-def-real-complex-and-quaternionic-type-of-an-irreducible-represe. -/
def HasFrobeniusSchurType {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) : FrobeniusSchurType → Prop
  | .real => ρ.IsIrreducible ∧ Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℝ)
  | .complex => ρ.IsIrreducible ∧ Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℂ)
  | .quaternionic => ρ.IsIrreducible ∧ Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] ℍ[ℝ])

end Representation

namespace InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *sesquilinear form* `[-,-] : V_ℍ × V_ℍ → ℍ` on the quaternionic extension of scalars
`V_ℍ = ℍ ⊗_ℝ V` of a real inner product space, `[q ⊗ v, r ⊗ w] = q ⟨v, w⟩ r̄`; in particular
`[1 ⊗ v, 1 ⊗ w] = ⟨v, w⟩`. It is `ℍ`-linear in the first and conjugate-linear in the second
variable.
See more: Schwede, Global homotopy theory, p. 138, prose (within Example 2.3.9).
Catalogue: ht-def-quaternionic-extension-of-scalars-and-induced-sesquilinear-f. -/
noncomputable def quaternionicForm : ℍ[ℝ] ⊗[ℝ] V →ₗ[ℝ] ℍ[ℝ] ⊗[ℝ] V →ₗ[ℝ] ℍ[ℝ] :=
  TensorProduct.curry <| (TensorProduct.rid ℝ ℍ[ℝ]).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lift ((Algebra.lmul ℝ ℍ[ℝ]).toLinearMap.compl₂
        ((MulOpposite.opLinearEquiv ℝ).symm.toLinearMap ∘ₗ Quaternion.starAe.toLinearMap)))
      (TensorProduct.lift (innerₗ V)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℝ ℍ[ℝ] V ℍ[ℝ] V).toLinearMap

/-- The *compact symplectic group* `Sp(V) = Sp(V_ℍ)`: the `ℍ`-linear automorphisms `A` of
`V_ℍ = ℍ ⊗_ℝ V` preserving the form, `[A x, A y] = [x, y]`. Defined for every real inner product
space; it is a compact Lie group when `V` is finite-dimensional, the source's case.
See more: Schwede, Global homotopy theory, Example 2.3.9.
Catalogue: ht-con-symplectic-group-compact-form. -/
noncomputable def compactSymplecticGroup :
    Subgroup ((ℍ[ℝ] ⊗[ℝ] V) ≃ₗ[ℍ[ℝ]] (ℍ[ℝ] ⊗[ℝ] V)) where
  carrier := {A | ∀ x y, quaternionicForm V (A x) (A y) = quaternionicForm V x y}
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB x y := (hA (B x) (B y)).trans (hB x y)
  inv_mem' {A} hA x y := by
    have h := hA (A⁻¹ x) (A⁻¹ y)
    rwa [show A (A⁻¹ x) = x from A.apply_symm_apply x,
      show A (A⁻¹ y) = y from A.apply_symm_apply y, eq_comm] at h

end InnerProductSpace

namespace MonoidValuedOrthogonalSpace

open OrthogonalSpace

/-- The *symplectic group* `Sp : V ↦ Sp(V)` as a monoid-valued orthogonal space, on the skeleton
of `L`: `Sp(ℝⁿ) = Sp(n)`, the quaternionic `n × n` matrices `A` with `Aᴴ A = 1` (the matrices of
`compactSymplecticGroup (EuclideanSpace ℝ (Fin n))`), topologised in `ℍ^{n × n}`; for an isometric
embedding `φ`, `Sp(φ)(A) = 1 + φ_ℍ (A - 1) φ_ℍᴴ = φ_ℍ A φ_ℍᴴ + (1 - φ_ℍ φ_ℍᴴ)`, conjugation by
`φ_ℍ` on its image and the identity on the orthogonal complement.
See more: Schwede, Global homotopy theory, Example 2.3.9.
Catalogue: ht-con-symplectic-group-compact-form. -/
noncomputable def symplecticGroup : MonoidValuedOrthogonalSpace.{0} where
  obj n := unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])
  map {n m} φ :=
    have hφ : (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ * φ.1.map (algebraMap ℝ ℍ[ℝ]) = 1 := by
      rw [← Matrix.conjTranspose_map _ (fun _ => by
          simp only [star_trivial, Quaternion.algebraMap_def, Quaternion.star_coe]),
        ← Matrix.map_mul, φ.2, Matrix.map_one _ (map_zero _) (map_one _)]
    have aux : ∀ X Y : Matrix (Fin n) (Fin n) ℍ[ℝ],
        (1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * X * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) *
          (1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * Y * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) =
        1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * (X + Y + X * Y) * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ :=
      fun X Y => by
        have h : φ.1.map (algebraMap ℝ ℍ[ℝ]) * X * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ *
            (φ.1.map (algebraMap ℝ ℍ[ℝ]) * Y * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) =
            φ.1.map (algebraMap ℝ ℍ[ℝ]) * (X * Y) * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ, hφ, Matrix.one_mul]
        rw [add_mul, one_mul, mul_add, mul_one, h]
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    have hstar : ∀ X : Matrix (Fin n) (Fin n) ℍ[ℝ],
        star (1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * X * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) =
        1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * Xᴴ * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ := fun X => by
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    { toFun := fun A => ⟨1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1) *
          (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ, by
        have hA := Unitary.mem_iff.1 A.2
        rw [Matrix.star_eq_conjTranspose] at hA
        refine Unitary.mem_iff.2 ⟨?_, ?_⟩
        · rw [hstar, aux, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            show (A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ - 1 + ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1)
              + ((A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ - 1) * ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1)
              = 0 by
              calc _ = (A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ * (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1 :=
                    by noncomm_ring
                _ = 0 := by rw [hA.1, sub_self]]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
        · rw [hstar, aux, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            show (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1 + ((A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ - 1)
              + ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1) * ((A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ - 1)
              = 0 by
              calc _ = (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) * (A : Matrix (Fin n) (Fin n) ℍ[ℝ])ᴴ - 1 :=
                    by noncomm_ring
                _ = 0 := by rw [hA.2, sub_self]]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]⟩
      map_one' := Subtype.ext (by
        simp only [OneMemClass.coe_one, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero])
      map_mul' := fun A B => Subtype.ext <| by
        change 1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) *
            (B : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1) * (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ =
          (1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * ((A : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1) *
            (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) *
          (1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * ((B : Matrix (Fin n) (Fin n) ℍ[ℝ]) - 1) *
            (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ)
        rw [aux]
        congr 3
        noncomm_ring }
  map_id n A := Subtype.ext <| by
    change 1 + (1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℍ[ℝ]) * (A.1 - 1) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℍ[ℝ]))ᴴ = A.1
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    simp only [one_mul, Matrix.conjTranspose_one, mul_one, add_sub_cancel]
  map_comp φ ψ A := Subtype.ext <| by
    change 1 + (ψ.1 * φ.1).map (algebraMap ℝ ℍ[ℝ]) * (A.1 - 1) *
        ((ψ.1 * φ.1).map (algebraMap ℝ ℍ[ℝ]))ᴴ =
      1 + ψ.1.map (algebraMap ℝ ℍ[ℝ]) * ((1 + φ.1.map (algebraMap ℝ ℍ[ℝ]) * (A.1 - 1) *
        (φ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ) - 1) * (ψ.1.map (algebraMap ℝ ℍ[ℝ]))ᴴ
    simp only [Matrix.map_mul, Matrix.mul_assoc, Matrix.conjTranspose_mul, add_sub_cancel_left]
  continuous_map n m := by
    have he : Continuous fun φ : IsometricEmbedding n m => φ.1.map (algebraMap ℝ ℍ[ℝ]) :=
      continuous_subtype_val.matrix_map (continuous_algebraMap ℝ ℍ[ℝ])
    refine continuous_induced_rng.2 ?_
    exact continuous_const.add (((he.comp continuous_fst).matrix_mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).matrix_mul
      (he.comp continuous_fst).matrix_conjTranspose)

end MonoidValuedOrthogonalSpace

namespace Representation

/-- The *permutation representation* of `Σ_m` on `ℝ^m` (with its standard inner product):
`σ` moves coordinate `i` to position `σ i`, `(σ · x)ᵢ = x_{σ⁻¹ i}`.
See more: Schwede, Global homotopy theory, p. 538, unnumbered, within the proof of Theorem 5.4.12.
Catalogue: ht-not-reduced-permutation-representation. -/
noncomputable def coordinatePermutation (m : ℕ) :
    Representation ℝ (Equiv.Perm (Fin m)) (EuclideanSpace ℝ (Fin m)) where
  toFun σ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv.toLinearMap
  map_one' := by
    ext x i
    simp only [Equiv.Perm.one_def, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_refl, _root_.Equiv.refl_apply,
      Module.End.one_apply]
  map_mul' σ τ := by
    ext x i
    simp only [Equiv.Perm.mul_def, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, _root_.Equiv.symm_trans,
      _root_.Equiv.trans_apply, Module.End.mul_apply]

/-- The *reduced permutation representation* `ν_m = {x ∈ ℝ^m | x₁ + ⋯ + xₘ = 0}` of `Σ_m`, a
subrepresentation of `ℝ^m` with `Σ_m` permuting coordinates. `ν_0 = ν_1 = 0`, and `ν_2` is the
sign representation.
See more: Schwede, Global homotopy theory, p. 538, unnumbered, within the proof of Theorem 5.4.12.
Catalogue: ht-not-reduced-permutation-representation. -/
noncomputable def reducedPermutation (m : ℕ) : Subrepresentation (coordinatePermutation m) where
  toSubmodule :=
    { carrier := {x | ∑ i, x i = 0}
      add_mem' {a b} ha hb := by
        simp_all only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib, add_zero]
      zero_mem' := by simp only [Set.mem_ofPred_eq, PiLp.zero_apply, Finset.sum_const_zero]
      smul_mem' c x hx := by
        simp_all only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          mul_zero] }
  apply_mem_toSubmodule σ x hx := by
    first
    | exact hx
    | change ∑ i, x (σ.symm i) = 0
      rw [Equiv.sum_comp σ.symm (fun i => x i)]
      exact hx

/-- For a representation `V` of `G` by isometries, `V^⊥ = V - V^G` is the orthogonal complement in
`V` of the subspace `V^G` of `G`-invariant vectors; it is a subrepresentation.
See more: Schwede, Global homotopy theory, §6.1, unnumbered (p. 578).
Catalogue: ht-not-notation-v-for-the-complement-of-the-fixed-subspace. -/
noncomputable def fixedComplement {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (ρ : Representation 𝕜 G V)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_𝕜 = ⟪x, y⟫_𝕜) : Subrepresentation ρ where
  toSubmodule := ρ.invariantsᗮ
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [← (mem_invariants ρ u).1 hu g, hρ]
    exact hv u hu

end Representation
