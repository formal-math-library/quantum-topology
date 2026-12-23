import Canon.Published2.NilHecke.ArtinBasis
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the Artin basis

The members of the basis are the staircase monomials.  In two variables
`x₁ = (x₀ + x₁) · 1 - 1 · x₀`.
-/

namespace Published2.NilHecke.ArtinBasisSanity

open MvPolynomial

/-- Value. The members of the basis are the staircase monomials. -/
theorem staircaseBasis_apply (k : Type*) [CommRing k] (n : ℕ) (b : staircase n) :
    staircaseBasis k n b = monomial b.1 1 := by
  rw [staircaseBasis, Module.Basis.mk_apply]

/-- Value. In one variable the only member is `1`. -/
theorem staircaseBasis_one (b : staircase 1) : staircaseBasis ℚ 1 b = 1 := by
  have hb : b.1 = 0 := Finsupp.ext fun t => by
    rw [Subsingleton.elim t 0]
    exact Nat.le_zero.1 (b.2 0)
  rw [staircaseBasis_apply, hb]
  rfl

/-- Property. The polynomials in `n` variables are a free module of rank `n!` over the symmetric
ones. -/
theorem finrank_symmetricSubalgebra (k : Type*) [Field k] (n : ℕ) :
    Module.finrank (symmetricSubalgebra (Fin n) k) (MvPolynomial (Fin n) k) = n.factorial := by
  rw [Module.finrank_eq_nat_card_basis (staircaseBasis k n), Nat.card_coe_set_eq, ncard_staircase]

/-- Value. In two variables `x₁` is the symmetric polynomial `x₀ + x₁` times the first member of the
basis, `1`, minus the second one, `x₀`. -/
theorem repr_X_one (h0 : 0 ∈ staircase 2) (h1 : Finsupp.single 0 1 ∈ staircase 2) :
    ((staircaseBasis ℚ 2).repr (X 1) ⟨0, h0⟩ : MvPolynomial (Fin 2) ℚ) = X 0 + X 1 ∧
      ((staircaseBasis ℚ 2).repr (X 1) ⟨Finsupp.single 0 1, h1⟩ : MvPolynomial (Fin 2) ℚ) = -1 := by
  have hs : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ∈ symmetricSubalgebra (Fin 2) ℚ := fun σ => by
    have := Fintype.sum_equiv σ (fun i => (X (σ i) : MvPolynomial (Fin 2) ℚ)) X fun _ => rfl
    simpa using this
  have h : (X 1 : MvPolynomial (Fin 2) ℚ) =
      (⟨X 0 + X 1, hs⟩ : symmetricSubalgebra (Fin 2) ℚ) • staircaseBasis ℚ 2 ⟨0, h0⟩ -
        staircaseBasis ℚ 2 ⟨Finsupp.single 0 1, h1⟩ := by
    rw [staircaseBasis_apply, staircaseBasis_apply, Subalgebra.smul_def, smul_eq_mul]
    show X 1 = (X 0 + X 1) * 1 - X 0
    ring
  have hne : (⟨0, h0⟩ : staircase 2) ≠ ⟨Finsupp.single 0 1, h1⟩ := fun h => by
    simpa using DFunLike.congr_fun (Subtype.ext_iff.1 h) 0
  have hr := congrArg (staircaseBasis ℚ 2).repr h
  rw [map_sub, map_smul, Module.Basis.repr_self, Module.Basis.repr_self] at hr
  rw [hr]
  simp [hne, hne.symm]

end Published2.NilHecke.ArtinBasisSanity
