/-
The classical shadow of a class of irreducible representations.
-/
import Canon.RepresentationTheory.CentralCharacter
import Canon.RingTheory.CharacterZariski

/-!
# Classical shadows

Let `R` be an algebra over an algebraically closed field `k` and let `Z` be its centre.  The
maximal spectrum of `Z` is the variety of classical shadows of `R`.  An irreducible representation
of `R` has a central character, and the *classical shadow* of the representation is the point of
this variety that corresponds to the central character: its kernel, a maximal ideal of `Z`.
Equivalent representations have the same classical shadow, so the classical shadow is attached to
a class of irreducible representations.

## Main definitions

* `MatrixRep.Irrep.classicalShadow x`: the classical shadow of the class `x`.
-/

namespace MatrixRep

namespace Irrep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Over an algebraically closed field, a class of irreducible representations determines exactly
one point `m` of the maximal spectrum of the centre with the following property: `m` is the kernel
of an algebra homomorphism `τ` from the centre to `k` that is a central character of every
representation in the class. -/
theorem existsUnique_classicalShadow [IsAlgClosed k] (x : Irrep k R) :
    ∃! m : MaximalSpectrum (Subalgebra.center k R),
      ∃ τ : Subalgebra.center k R →ₐ[k] k,
        m = AlgHom.kerMaximal k (Subalgebra.center k R) τ ∧
          ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
            mk ρ h = x → HasCentralCharacter ρ τ := by
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_centralCharacter x
  refine ⟨AlgHom.kerMaximal k (Subalgebra.center k R) τ, ⟨τ, rfl, hτ⟩, ?_⟩
  rintro m ⟨τ', rfl, hτ'⟩
  rw [huniq τ' hτ']

/-- The classical shadow of a class `x` of irreducible representations of the `k`-algebra `R`,
where `k` is algebraically closed: the point of the maximal spectrum of the centre of `R` that
corresponds to the central character of the representations in the class, that is, the kernel of
their central character.  A central element lies in this maximal ideal exactly when it acts by
zero in the representations of the class.

See more: fkl-unicity p.34
See more: fkl-unicity p.31
Convention: defined for every algebra over an algebraically closed field, on classes of equivalent representations, which have one central character; the source uses it for the skein algebra of a surface at a root of unity, over the complex numbers -/
noncomputable def classicalShadow [IsAlgClosed k] (x : Irrep k R) :
    MaximalSpectrum (Subalgebra.center k R) :=
  Classical.choose
    (show ∃ m : MaximalSpectrum (Subalgebra.center k R),
        ∃ τ : Subalgebra.center k R →ₐ[k] k,
          m = AlgHom.kerMaximal k (Subalgebra.center k R) τ ∧
            ∀ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
              mk ρ h = x → HasCentralCharacter ρ τ
      from (existsUnique_classicalShadow x).exists)

end Irrep

end MatrixRep
