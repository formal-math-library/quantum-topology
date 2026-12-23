/-
The central character map on classes of irreducible matrix representations.
-/
import Canon.RepresentationTheory.Irrep

/-!
# The central character map

Over an algebraically closed field `k`, every central element of a `k`-algebra `R` acts by a
scalar in an irreducible matrix representation, and the scalar depends only on the class of the
representation.  This gives the central character map from `MatrixRep.Irrep k R` to the set of
algebra homomorphisms from the centre of `R` to `k`.
-/

namespace MatrixRep

namespace Irrep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Every class is the class of some irreducible matrix representation. -/
theorem exists_mk_eq (x : Irrep k R) :
    ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ), mk ρ h = x := by
  obtain ⟨n, q⟩ := x
  induction q using Quotient.inductionOn with
  | _ ρ => exact ⟨n, ρ.1, ρ.2, rfl⟩

/-- Two irreducible representations of the same dimension have the same class exactly when they
are equivalent. -/
theorem mk_eq_mk_iff {n : ℕ} {ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    mk ρ₁ h₁ = mk ρ₂ h₂ ↔ IsEquivalent ρ₁ ρ₂ := by
  constructor
  · intro h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    exact Quotient.exact h'
  · intro h
    exact congrArg (Sigma.mk n) (Quotient.sound h)

/-- Over an algebraically closed field there is exactly one algebra homomorphism `τ` from the
centre to `k` such that every representation in a given class has central character `τ`. -/
theorem existsUnique_centralCharacter [IsAlgClosed k] (x : Irrep k R) :
    ∃! τ : Subalgebra.center k R →ₐ[k] k,
      ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        mk ρ h = x → HasCentralCharacter ρ τ := by
  obtain ⟨n, ρ, h, rfl⟩ := exists_mk_eq x
  obtain ⟨τ, hτ, huniq⟩ := h.existsUnique_hasCentralCharacter
  refine ⟨τ, ?_, fun τ' h' => huniq τ' (h' n ρ h rfl)⟩
  intro m σ hσ e
  have hm : m = n := congrArg Sigma.fst e
  subst hm
  obtain ⟨x, hx⟩ := (mk_eq_mk_iff hσ h).mp e
  intro z
  rw [hx (z : R), hτ z]
  simp

/-- The central character map `χ`: it sends a class of irreducible representations to the unique
algebra homomorphism `τ` from the centre of `R` to `k` such that each central element `z` acts as
the scalar matrix `τ z` in the representations of the class.

See more: fkl-unicity p.6 -/
noncomputable def centralCharacter [IsAlgClosed k] (x : Irrep k R) :
    Subalgebra.center k R →ₐ[k] k :=
  Classical.choose
    (show ∃ τ : Subalgebra.center k R →ₐ[k] k,
        ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
          mk ρ h = x → HasCentralCharacter ρ τ
      from (existsUnique_centralCharacter x).exists)

end Irrep

end MatrixRep
