import Canon.Lemmas.Quantum.Relabel
import Canon.Quantum.Relabel

/-!
# Tests for the relabelling of the qubits of a register

The tests show that relabelling is the conjugation by the unitary map that permutes the basis
vectors of the register along the relabelling, and that it is linear, multiplicative and unital.
They prove that relabelling along the identity does nothing, that it is compatible with composition
and inverses, and that it commutes with adjoints. They show that a product operator is carried to
the product operator of the relabelled family and a Pauli operator on the qubit `e` to the same
Pauli operator on the qubit `g e`, and compute the exchange of two qubits.
-/

namespace Quantum

namespace RelabelTest

open Matrix

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-! ### Conjugation by the permutation of the basis vectors -/

/-- The relabelled operator is `W A W⁻¹`, where `W` is the isometry of the registers that sends the
vector with coordinates `v` to the vector whose coordinate at a bit string `x` of the new register
is the coordinate of `v` at the bit string `x ∘ g` of the old one. -/
theorem relabel_apply (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (φ : EuclideanSpace ℂ (κ → ZMod 2)) :
    relabel g A φ =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (g.arrowCongr (Equiv.refl (ZMod 2)))
        (A ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (g.arrowCongr (Equiv.refl (ZMod 2)))).symm
          φ)) := by
  rw [relabel_eq_conj]
  rfl

/-- The relabelled operator sends the basis vector of the bit string `x ∘ g.symm` to the image
under the permutation of the basis vectors of what the operator does to the basis vector of
`x`. -/
theorem relabel_apply_single (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) :
    relabel g A (EuclideanSpace.single (x ∘ g.symm) 1) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (g.arrowCongr (Equiv.refl (ZMod 2)))
        (A (EuclideanSpace.single x 1)) := by
  rw [relabel_apply]
  congr 2
  ext y
  simp only [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, PiLp.single_apply]
  have h : (g.arrowCongr (Equiv.refl (ZMod 2))).symm.symm y = y ∘ g.symm := rfl
  rw [h]
  by_cases hy : y = x
  · subst hy; simp
  · have : y ∘ g.symm ≠ x ∘ g.symm := fun h' => hy (by
      funext j
      have := congrFun h' (g j)
      simpa using this)
    simp [hy, this]

/-! ### Linearity and multiplicativity -/

/-- Relabelling is additive. -/
theorem relabel_add (g : ι ≃ κ)
    (A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (A + B) = relabel g A + relabel g B := by
  simp only [relabel_eq_conj, map_add]

/-- Relabelling commutes with multiplication by complex numbers. -/
theorem relabel_smul (g : ι ≃ κ) (c : ℂ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (c • A) = c • relabel g A := by
  simp only [relabel_eq_conj, map_smul]

/-- Relabelling is multiplicative: the relabelled composition is the composition of the relabelled
operators, in the same order. -/
theorem relabel_mul (g : ι ≃ κ)
    (A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g (A * B) = relabel g A * relabel g B :=
  _root_.Quantum.relabel_mul g A B

/-- Relabelling carries the identity to the identity. -/
theorem relabel_one (g : ι ≃ κ) :
    relabel g (1 : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) = 1 := by
  simp only [relabel_eq_conj, map_one]

/-! ### Functoriality and adjoints -/

/-- Relabelling along the identity does nothing. -/
theorem relabel_refl (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel (Equiv.refl ι) A = A := by
  have hA := (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) A).symm
  generalize (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A = M at hA
  subst hA
  rw [relabel_toEuclideanCLM]
  rfl

/-- Relabelling along a composition is the composition of the relabellings. -/
theorem relabel_trans (g : ι ≃ κ) (h : κ ≃ μ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel (g.trans h) A = relabel h (relabel g A) := by
  have hA := (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) A).symm
  generalize (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A = M at hA
  subst hA
  rw [relabel_toEuclideanCLM, relabel_toEuclideanCLM, relabel_toEuclideanCLM]
  rfl

/-- Relabelling along the inverse undoes the relabelling. -/
theorem relabel_symm_relabel (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    relabel g.symm (relabel g A) = A := by
  rw [← relabel_trans, Equiv.self_trans_symm, relabel_refl]

/-- Relabelling commutes with taking adjoints. -/
theorem star_relabel (g : ι ≃ κ)
    (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    star (relabel g A) = relabel g (star A) := by
  have hA := (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) A).symm
  generalize (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A = M at hA
  subst hA
  rw [relabel_toEuclideanCLM, ← map_star, ← map_star, relabel_toEuclideanCLM]
  rfl

/-! ### Product operators and Pauli operators -/

/-- Relabelling the qubits of a product operator relabels the family of one-qubit matrices: the
matrix at the qubit `g j` of the new register is the matrix at the qubit `j` of the old one. -/
theorem relabel_tensorOp (g : ι ≃ κ) (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    relabel g (tensorOp u) = tensorOp (u ∘ g.symm) :=
  _root_.Quantum.relabel_tensorOp g u

/-- Relabelling carries the operator acting by `m` on the qubit `e` to the operator acting by `m`
on the qubit `g e`. -/
theorem relabel_tensorOp_update_one (g : ι ≃ κ) (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    relabel g (tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e m)) =
      tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) (g e) m) :=
  relabel_siteOp g e m

/-- Relabelling carries `σˣ` on the qubit `e` to `σˣ` on the qubit `g e`. -/
theorem relabel_pauliX (g : ι ≃ κ) (e : ι) : relabel g (pauliX e) = pauliX (g e) := by
  rw [pauliX_eq_siteOp, pauliX_eq_siteOp]
  exact relabel_siteOp g e sigmaX

/-- Relabelling carries `σʸ` on the qubit `e` to `σʸ` on the qubit `g e`. -/
theorem relabel_pauliY (g : ι ≃ κ) (e : ι) : relabel g (pauliY e) = pauliY (g e) :=
  _root_.Quantum.relabel_pauliY g e

/-- Relabelling carries `σᶻ` on the qubit `e` to `σᶻ` on the qubit `g e`. -/
theorem relabel_pauliZ (g : ι ≃ κ) (e : ι) : relabel g (pauliZ e) = pauliZ (g e) :=
  _root_.Quantum.relabel_pauliZ g e

/-! ### The exchange of two qubits -/

/-- Exchanging the two qubits of a register carries `σˣ₀ σᶻ₁` to `σᶻ₀ σˣ₁`. -/
theorem relabel_swap_pauliX_mul_pauliZ :
    relabel (Equiv.swap (0 : Fin 2) 1) (pauliX 0 * pauliZ 1) = pauliZ 0 * pauliX 1 := by
  rw [relabel_mul, relabel_pauliX, relabel_pauliZ, Equiv.swap_apply_left, Equiv.swap_apply_right,
    pauliX_eq_siteOp, pauliZ_eq_siteOp]
  exact siteOp_comm_of_ne (by decide) _ _

/-- Exchanging the two qubits of a register moves `σᶻ` on the first qubit: the result is not `σᶻ`
on the first qubit. -/
theorem relabel_swap_pauliZ_ne :
    relabel (Equiv.swap (0 : Fin 2) 1) (pauliZ 0) ≠ pauliZ 0 := by
  rw [relabel_pauliZ, Equiv.swap_apply_left, pauliZ_eq_siteOp, pauliZ_eq_siteOp]
  intro h
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective h
  have h2 := congrFun (congrFun h1 ![1, 0]) ![1, 0]
  simp [Fin.prod_univ_two, sigmaZ_apply] at h2
  norm_num at h2

end RelabelTest

end Quantum
