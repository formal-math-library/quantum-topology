import Canon.Other.Proofs.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.QuantumGroup.Hopf
import Canon.Other.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of highest weight modules

The tensor product `V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` of integrable highest weight modules, built from the
left one factor at a time, with the action of the quantum group through the comultiplication
`E_i ↦ E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ↦ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, which is the opposite of the one of
`Canon.QuantumGroup.instHopfAlgebra`; its integral form, and the standard vectors.

## Main definitions

* `Canon.QuantumGroup.HighestWeightTensor D n`
* `Canon.QuantumGroup.HighestWeightTensor.highest`
* `Canon.QuantumGroup.HighestWeightTensor.integralForm`
* `Canon.QuantumGroup.HighestWeightTensor.doubleStandardVector`
* `Canon.QuantumGroup.HighestWeightTensor.standardVector`
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup

universe u

variable {I : Type u} {D : CartanDatum I}

/-- The integral form `V_λ^ℤ` of a highest weight module: the image of `_A f` under `x ↦ x v_λ`.


-/
def integralHighestWeight (D : CartanDatum I) (n : I → ℕ) :
    AddSubgroup (HighestWeightModule D n) :=
  (NegativeHalf.integralForm D).toSubring.toAddSubgroup.map
    (projHighestWeight D n).toAddMonoidHom

/-- The tensor product `V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` over `ℚ(q)` of the integrable modules of the highest
weights with values `n k i` on the simple coroots, nested from the left, starting from the field.


-/
def HighestWeightTensor (D : CartanDatum I) :
    ∀ {ℓ : ℕ}, (Fin ℓ → I → ℕ) → ModuleCat.{u} (RatFunc ℚ)
  | 0, _ => ModuleCat.of (RatFunc ℚ) (ULift.{u} (RatFunc ℚ))
  | m + 1, n => ModuleCat.of (RatFunc ℚ)
      (HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ] HighestWeightModule D (n (Fin.last m)))

namespace HighestWeightTensor

variable {ℓ : ℕ} {n : Fin ℓ → I → ℕ}

/-- The action of the quantum group on the tensor product, through the comultiplication
`E ↦ E ⊗ 1 + K ⊗ E`, `F ↦ F ⊗ K⁻¹ + 1 ⊗ F`: on the last step an element acts by its opposite
comultiplication, and on the field by the counit.

-/
def action (D : CartanDatum I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (HighestWeightTensor D n)
  | 0, _ => (Algebra.ofId (RatFunc ℚ) _).comp (counitHom D.rootLattice qVar)
  | m + 1, n => Module.endTensorEndAlgHom.comp <|
      (Algebra.TensorProduct.map (action D (Fin.init n))
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (HighestWeightModule D (n (Fin.last m))))).comp <|
        (Algebra.TensorProduct.comm (RatFunc ℚ) _ _).toAlgHom.comp (comulHom D.rootLattice qVar)

instance : Module (QuantumGroup D.rootLattice qVar) (HighestWeightTensor D n) :=
  Module.compHom _ (action D n).toRingHom

lemma smul_def (u : QuantumGroup D.rootLattice qVar) (x : HighestWeightTensor D n) :
    u • x = action D n u x := rfl

/-- Laurent polynomials act through their inclusion in `ℚ(q)`. -/
instance : Module (LaurentPolynomial ℤ) (HighestWeightTensor D n) :=
  Module.compHom _ integralLaurentHom

/-- The scalar action of a Laurent polynomial. -/
lemma laurent_smul_def (c : LaurentPolynomial ℤ) (x : HighestWeightTensor D n) :
    c • x = integralLaurentHom c • x := rfl

instance : IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar)
    (HighestWeightTensor D n) :=
  ⟨fun c u x => by rw [smul_def, map_smul]; rfl⟩

variable (D n) in
/-- The operator of the generator `E i` on the tensor product.

-/
def raising (i : I) : Module.End (RatFunc ℚ) (HighestWeightTensor D n) := action D n (E i)

variable (D n) in
/-- The operator of the generator `F i` on the tensor product.

-/
def lowering (i : I) : Module.End (RatFunc ℚ) (HighestWeightTensor D n) := action D n (F i)

lemma raising_apply (i : I) (x : HighestWeightTensor D n) :
    raising D n i x = (E i : QuantumGroup D.rootLattice qVar) • x := rfl

lemma lowering_apply (i : I) (x : HighestWeightTensor D n) :
    lowering D n i x = (F i : QuantumGroup D.rootLattice qVar) • x := rfl

variable (D) in
/-- The empty product is the field. -/
def empty (n : Fin 0 → I → ℕ) : RatFunc ℚ ≃ₗ[RatFunc ℚ] HighestWeightTensor D n :=
  ULift.moduleEquiv.symm

variable (D) in
/-- A product of `ℓ + 1` modules is that of the first `ℓ`, tensored with the last one. -/
def snoc {m : ℕ} (n : Fin (m + 1) → I → ℕ) :
    HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ] HighestWeightModule D (n (Fin.last m))
      ≃ₗ[RatFunc ℚ] HighestWeightTensor D n :=
  LinearEquiv.refl _ _

lemma smul_empty {n : Fin 0 → I → ℕ} (u : QuantumGroup D.rootLattice qVar) (c : RatFunc ℚ) :
    u • empty D n c = empty D n (counitHom D.rootLattice qVar u * c) := rfl

lemma smul_snoc {m : ℕ} {n : Fin (m + 1) → I → ℕ} (u : QuantumGroup D.rootLattice qVar)
    (x : HighestWeightTensor D (Fin.init n)) (y : HighestWeightModule D (n (Fin.last m))) :
    u • snoc D n (x ⊗ₜ y) = snoc D n
      (Module.endTensorEndAlgHom (R := RatFunc ℚ) (S := RatFunc ℚ) (A := RatFunc ℚ)
        (Algebra.TensorProduct.map (action D (Fin.init n))
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (HighestWeightModule D (n (Fin.last m))))
          (Algebra.TensorProduct.comm (RatFunc ℚ) _ _ (comulHom D.rootLattice qVar u))) (x ⊗ₜ y)) :=
  rfl

/-- The raising generator on a product: `E ↦ E ⊗ 1 + K ⊗ E`. -/
lemma E_smul_snoc {m : ℕ} {n : Fin (m + 1) → I → ℕ} (i : I)
    (x : HighestWeightTensor D (Fin.init n)) (y : HighestWeightModule D (n (Fin.last m))) :
    (E i : QuantumGroup D.rootLattice qVar) • snoc D n (x ⊗ₜ y) =
      snoc D n (((E i : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ y) +
        snoc D n (((Ki i : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ
          ((E i : QuantumGroup D.rootLattice qVar) • y)) := by
  rw [smul_snoc, comulHom_E]
  simp only [map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
    map_one, LinearMap.add_apply]
  exact add_comm _ _

/-- The lowering generator on a product: `F ↦ F ⊗ K⁻¹ + 1 ⊗ F`. -/
lemma F_smul_snoc {m : ℕ} {n : Fin (m + 1) → I → ℕ} (i : I)
    (x : HighestWeightTensor D (Fin.init n)) (y : HighestWeightModule D (n (Fin.last m))) :
    (F i : QuantumGroup D.rootLattice qVar) • snoc D n (x ⊗ₜ y) =
      snoc D n (((F i : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ
          ((K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • y)) +
        snoc D n (x ⊗ₜ ((F i : QuantumGroup D.rootLattice qVar) • y)) := by
  rw [smul_snoc, comulHom_F]
  simp only [map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
    map_one, LinearMap.add_apply]
  exact add_comm _ _

/-- A group-like generator on a product. -/
lemma K_smul_snoc {m : ℕ} {n : Fin (m + 1) → I → ℕ} (γ : I →₀ ℤ)
    (x : HighestWeightTensor D (Fin.init n)) (y : HighestWeightModule D (n (Fin.last m))) :
    (K γ : QuantumGroup D.rootLattice qVar) • snoc D n (x ⊗ₜ y) =
      snoc D n (((K γ : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ
        ((K γ : QuantumGroup D.rootLattice qVar) • y)) := by
  rw [smul_snoc, comulHom_K D.rootLattice qVar γ]
  rfl

/-- The tensor product `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` of the highest weight vectors.

-/
def highest (D : CartanDatum I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), HighestWeightTensor D n
  | 0, n => empty D n 1
  | m + 1, n => snoc D n (highest D (Fin.init n) ⊗ₜ highestWeightVector D (n (Fin.last m)))

/-- The integral form `V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ`: the `ℤ[q, q⁻¹]`-span, in the tensor product
over `ℚ(q)`, of the products of integral vectors, with `ℤ[q, q⁻¹]` for the empty product.


-/
def integralForm (D : CartanDatum I) :
    ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), Submodule (LaurentPolynomial ℤ) (HighestWeightTensor D n)
  | 0, n => Submodule.span _ {empty D n 1}
  | m + 1, n => Submodule.span _
      {z | ∃ x ∈ integralForm D (Fin.init n), ∃ y ∈ integralHighestWeight D (n (Fin.last m)),
        z = snoc D n (x ⊗ₜ y)}

/-- The standard vector of a list of strands read from the right: a lowering generator for each
downward black strand, a raising one for each upward, a highest weight vector tensored on the right
for each red one. -/
def standardVectorFromRight (D : CartanDatum I) :
    ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), List (Option (SignedIndex I)) → HighestWeightTensor D n
  | 0, n, [] => empty D n 1
  | 0, _, none :: _ => 0
  | _ + 1, _, [] => 0
  | m + 1, n, none :: w => snoc D n
      (standardVectorFromRight D (Fin.init n) w ⊗ₜ highestWeightVector D (n (Fin.last m)))
  | _, n, some (.neg i) :: w =>
      (F i : QuantumGroup D.rootLattice qVar) • standardVectorFromRight D n w
  | _, n, some (.pos i) :: w =>
      (E i : QuantumGroup D.rootLattice qVar) • standardVectorFromRight D n w

/-- Webster's vector `p_κ^i` of a double Stendhal triple, written as its strands from left to
right, `some (.neg i)` for a black strand labelled `i` oriented downwards, `some (.pos i)` for one
oriented upwards and `none` for a red one: when the rightmost strand is red it is the vector of the
others tensored with `v_{λ_ℓ}`, when it is black it is `F_i` or `E_i` of that vector, and the
vector of no strands is `1`.


-/
def doubleStandardVector (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ)
    (w : List (Option (SignedIndex I))) : HighestWeightTensor D n :=
  standardVectorFromRight D n w.reverse

/-- Webster's vector `p_κ^i` of a Stendhal triple, written as its strands from left to right,
`some i` for a black strand labelled `i` and `none` for a red one: that of the double triple whose
black strands all point down.


-/
def standardVector (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (w : List (Option I)) :
    HighestWeightTensor D n :=
  doubleStandardVector D n (w.map (Option.map SignedIndex.neg))

end HighestWeightTensor

end Canon.QuantumGroup

end
