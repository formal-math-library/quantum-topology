import Canon.Skein.Representations
import Canon.Skein.RingTheory
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Canon.Skein

universe u

/-- [FKL unicity, p. 6, prose; classical Schur's lemma, cited without bibliographic reference]
INPUT. Let `ρ : R → M_n(k)` be an irreducible `k`-representation of a `k`-algebra `R`, `k`
algebraically closed. If `z ∈ Z(R)` then `ρ(z)` is a scalar matrix: `ρ(z) = χ • 1` for some
`χ : k`. -/
theorem KRepresentation.exists_smul_one_eq_apply_center
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible) (z : Subring.center R) :
    ∃ χ : k, ρ.toAlgHom (z : R) = χ • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) k) := sorry

/-- [FKL unicity, p. 5, prose; classical Wedderburn's theorem, cited to [14, Theorem 2.61]]
INPUT. If `R` is a prime `k`-algebra that is finite-dimensional over `k` (`k` algebraically
closed), then `R ≅ M_n(k)` for some positive integer `n`, and the representation this
isomorphism gives is the only irreducible `k`-representation of `R` up to equivalence. -/
theorem KRepresentation.exists_algEquiv_matrix_of_isPrimeRing_finiteDimensional
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [IsPrimeRing R] [FiniteDimensional k R] :
    ∃ (n : ℕ) (hn : 0 < n) (e : R ≃ₐ[k] Matrix (Fin n) (Fin n) k),
      (⟨n, hn, e.toAlgHom⟩ : KRepresentation k R).IsIrreducible ∧
      ∀ σ : KRepresentation k R, σ.IsIrreducible →
        KRepresentation.Equivalent σ ⟨n, hn, e.toAlgHom⟩ := sorry

/-- [FKL unicity, p. 6, prose, eq. (2.1)] Two irreducible `k`-representations `ρ₁, ρ₂` of a
`k`-algebra `R` (`k` algebraically closed) are equivalent if and only if `ker ρ₁ = ker ρ₂`. -/
theorem KRepresentation.equivalent_iff_ker_eq
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    (ρ₁ ρ₂ : KRepresentation k R) (hρ₁ : ρ₁.IsIrreducible) (hρ₂ : ρ₂.IsIrreducible) :
    KRepresentation.Equivalent ρ₁ ρ₂ ↔
      TwoSidedIdeal.ker ρ₁.toAlgHom = TwoSidedIdeal.ker ρ₂.toAlgHom := sorry

/-- [FKL unicity, p. 6, prose, eq. (2.1)] Consequently, `ρ ↦ ker ρ` gives a bijection between
`Irrep_k(R)` and the `k`-cofinite prime ideals of `R` (`k` algebraically closed): the prime
two-sided ideals `I` with `R ⧸ I` finite-dimensional and nonzero over `k`. The converse direction
(same kernel implies equivalent) is where the classical Skolem–Noether theorem is invoked in the
source; it is not separately stated here since it is subsumed into this bijection. -/
theorem KRepresentation.exists_bijective_ker
    {k R : Type u} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] :
    ∃ f : Irrep k R → {I : TwoSidedIdeal R // TwoSidedIdeal.IsPrime I ∧
        FiniteDimensional k I.ringCon.Quotient ∧ Nontrivial I.ringCon.Quotient},
      Function.Bijective f ∧
      ∀ (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible),
        (f (Quot.mk _ ⟨ρ, hρ⟩) : TwoSidedIdeal R) = TwoSidedIdeal.ker ρ.toAlgHom := sorry

end Canon.Skein
