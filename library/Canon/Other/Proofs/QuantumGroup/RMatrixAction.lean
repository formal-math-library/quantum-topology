import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralForm
import Canon.Other.Proofs.QuantumGroup.PBW
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.Other.Proofs.QuantumGroup.WeightForm
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The R-matrix and ribbon element on modules at a root of unity

The universal R-matrix of the quantum group at `ζ = s ^ L` lies in a completion; it is used
through its action on the tensor product of two modules with weights. The divided root monomials
of the formula lie in Lusztig's integral form, as his symmetries preserve it, so their images in
the specialisation act on every module.

## Main definitions

* `Canon.LusztigSpecialisation.IsRMatrixAction`: an endomorphism of `V ⊗ W` is the action of `R`.
* `Canon.LusztigSpecialisation.IsRMatrixCommutor`: a map `V ⊗ W → W ⊗ V` is the flip after `R`.
* `Canon.LusztigSpecialisation.IsInverseRibbonAction`: an endomorphism of `V` is the twist.
-/

noncomputable section

open TensorProduct

namespace Canon

namespace QuantumGroup

section Monomial

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]
  {k : Type*} [Field k] (R : RootDatum D X) (q : kˣ) (w : List I)

/-- The product `E₁^(m₁) ⋯ Eₙ^(mₙ)` of divided powers of root vectors, in increasing order. -/
def rMatrixMonomialE (m : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r =>
    (qFactorial (q ^ D.d (w.get r)) (m r))⁻¹ • rootVectorE R q w r ^ m r).prod

/-- The product `F₁^(m₁) ⋯ Fₙ^(mₙ)` of divided powers of root vectors, in increasing order. -/
def rMatrixMonomialF (m : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r =>
    (qFactorial (q ^ D.d (w.get r)) (m r))⁻¹ • rootVectorF R q w r ^ m r).prod

end Monomial

section Integral

open lusztigForm

variable {I : Type*} {D : CartanDatum I}

/-- The monomials in the divided root vectors of a word in the `E j` lie in the form over
`ℤ[q, q⁻¹]`. -/
theorem rMatrixMonomialE_mem_integerForm (w : List I) (m : Fin w.length → ℕ) :
    rMatrixMonomialE D.rootLattice qVar w m ∈ integerForm D :=
  list_prod_mem fun x hx => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    exact inv_qFactorial_smul_rootVectorE_pow_mem w r (m r)

/-- The monomials in the divided root vectors of a word in the `F j` lie in the form over
`ℤ[q, q⁻¹]`. -/
theorem rMatrixMonomialF_mem_integerForm (w : List I) (m : Fin w.length → ℕ) :
    rMatrixMonomialF D.rootLattice qVar w m ∈ integerForm D :=
  list_prod_mem fun x hx => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    exact inv_qFactorial_smul_rootVectorF_pow_mem w r (m r)

/-- The monomials in the divided root vectors of a word in the `E j` are integral. -/
theorem rMatrixMonomialE_mem_lusztigForm (w : List I) (m : Fin w.length → ℕ) :
    rMatrixMonomialE D.rootLattice qVar w m ∈ lusztigForm D :=
  integerForm_le (rMatrixMonomialE_mem_integerForm w m)

/-- The monomials in the divided root vectors of a word in the `F j` are integral. -/
theorem rMatrixMonomialF_mem_lusztigForm (w : List I) (m : Fin w.length → ℕ) :
    rMatrixMonomialF D.rootLattice qVar w m ∈ lusztigForm D :=
  integerForm_le (rMatrixMonomialF_mem_integerForm w m)

end Integral

end QuantumGroup

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] (D : CartanDatum I) {k : Type*} [Field k] [CharZero k]

/-- The coefficient `∏ q_β^(m(m+1)/2) (1 - q_β^(-2))^m [m]!` of a monomial, at `q = ζ`. -/
def rMatrixCoefficient (ζ : kˣ) (word : List I) (m : Fin word.length → ℕ) : k :=
  ∏ r, ((ζ ^ D.d (word.get r) : kˣ) : k) ^ (m r * (m r + 1) / 2) *
    (1 - (((ζ ^ D.d (word.get r)) ^ 2)⁻¹ : kˣ)) ^ m r * qFactorial (ζ ^ D.d (word.get r)) (m r)

/-- The weight `∑ m_r β_r` of a monomial, in fundamental coordinates. -/
def monomialWeight (word : List I) (m : Fin word.length → ℕ) : I → ℤ :=
  ∑ r, m r • D.weightLattice.rootHom (D.wordRoot word r)

/-- The monomial `E₁^(m₁) ⋯ Eₙ^(mₙ)` in divided root vectors, as an element of Lusztig's form, to
which it belongs by `rMatrixMonomialE_mem_lusztigForm`. -/
def formMonomialE (word : List I) (m : Fin word.length → ℕ) : lusztigForm D :=
  ⟨QuantumGroup.rMatrixMonomialE D.rootLattice qVar word m,
    QuantumGroup.rMatrixMonomialE_mem_lusztigForm word m⟩

/-- The monomial `F₁^(m₁) ⋯ Fₙ^(mₙ)` in divided root vectors, as an element of Lusztig's form, to
which it belongs by `rMatrixMonomialF_mem_lusztigForm`. -/
def formMonomialF (word : List I) (m : Fin word.length → ℕ) : lusztigForm D :=
  ⟨QuantumGroup.rMatrixMonomialF D.rootLattice qVar word m,
    QuantumGroup.rMatrixMonomialF_mem_lusztigForm word m⟩

omit [Fintype I] in
@[simp]
lemma coe_formMonomialE (word : List I) (m : Fin word.length → ℕ) :
    (formMonomialE D word m : GenericQuantumGroup D) =
      QuantumGroup.rMatrixMonomialE D.rootLattice qVar word m := rfl

omit [Fintype I] in
@[simp]
lemma coe_formMonomialF (word : List I) (m : Fin word.length → ℕ) :
    (formMonomialF D word m : GenericQuantumGroup D) =
      QuantumGroup.rMatrixMonomialF D.rootLattice qVar word m := rfl

variable (ζ s : kˣ) (word : List I)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  (W : Type*) [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The term of the R-matrix at `m` on vectors `v`, `w` of weights `μ`, `ν`. -/
def rMatrixTerm (m : Fin word.length → ℕ) (μ ν : I → ℤ) (v : V) (w : W) : V ⊗[k] W :=
  (rMatrixCoefficient D ζ word m *
      ((s ^ (D.symmetriserGcd *
        D.weightExponent (μ + monomialWeight D word m) (ν - monomialWeight D word m)) : kˣ) : k)) •
    ((ofForm D ζ (formMonomialE D word m) • v) ⊗ₜ[k]
      (ofForm D ζ (formMonomialF D word m) • w))

/-- `R` is the action on `V ⊗ W` of the universal R-matrix of the quantum group at `ζ = s ^ L`
`R = q^(∑ α_i^∨ ⊗ λ_i) ∑ₘ ∏ᵣ q_β^(m(m+1)/2) (1 - q_β^(-2))^m [m]_β! E_β^(m) ⊗ F_β^(m)`, the
roots in the order of a reduced word of the longest element.


-/
def IsRMatrixAction (R : V ⊗[k] W →ₗ[k] V ⊗[k] W) : Prop :=
  s ^ D.weightDenominator = ζ ∧ D.IsLongestWord word ∧
    IsTypeOne D ζ V ∧ IsTypeOne D ζ W ∧
    ∀ μ ν, ∀ v ∈ weightSpace D ζ V μ, ∀ w ∈ weightSpace D ζ W ν,
      (Function.support fun m => rMatrixTerm D ζ s word V W m μ ν v w).Finite ∧
      R (v ⊗ₜ[k] w) = ∑ᶠ m, rMatrixTerm D ζ s word V W m μ ν v w

/-- `c` is the commutativity constraint `V ⊗ W → W ⊗ V` of the universal R-matrix: the flip composed
with the action of `R` on `V ⊗ W`.


-/
def IsRMatrixCommutor (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) : Prop :=
  ∃ R : V ⊗[k] W →ₗ[k] V ⊗[k] W, IsRMatrixAction D ζ s word V W R ∧
    c = (TensorProduct.comm k V W).toLinearMap ∘ₗ R

/-- The term at `m` of the Drinfeld element `u = ∑ S(b) a`, `R = ∑ a ⊗ b`, on a vector `v` of
weight `μ`. -/
def drinfeldTerm (m : Fin word.length → ℕ) (μ : I → ℤ) (v : V) : V :=
  (rMatrixCoefficient D ζ word m *
      ((s ^ (-(D.symmetriserGcd *
        D.weightExponent (μ + monomialWeight D word m) (μ + monomialWeight D word m))) : kˣ) : k)) •
    ((HopfAlgebra.antipode k (ofForm D ζ (formMonomialF D word m)) *
      ofForm D ζ (formMonomialE D word m)) • v)

/-- `θ` is the action on `V` of the inverse of the ribbon element `v = u K_2ρ⁻¹`, `u` the Drinfeld
element `∑ S(b) a` of the universal R-matrix `∑ a ⊗ b`: it preserves weights and `u θ = K_2ρ`.


-/
def IsInverseRibbonAction (θ : V →ₗ[k] V) : Prop :=
  s ^ D.weightDenominator = ζ ∧ D.IsLongestWord word ∧
    FiniteDimensional k V ∧ IsTypeOne D ζ V ∧
    ∀ μ, ∀ v ∈ weightSpace D ζ V μ,
      θ v ∈ weightSpace D ζ V μ ∧
      (Function.support fun m => drinfeldTerm D ζ s word V m μ (θ v)).Finite ∧
      ∑ᶠ m, drinfeldTerm D ζ s word V m μ (θ v) = pivotalElement D ζ • v

end LusztigSpecialisation

end Canon
