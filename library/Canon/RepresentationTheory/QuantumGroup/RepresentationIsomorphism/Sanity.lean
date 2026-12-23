import Canon.RepresentationTheory.QuantumGroup.RepresentationIsomorphism
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

open Polynomial

namespace RepresentationIsomorphismSanity

/-- The representation of `ℚ[X]` on `ℚ` in which `X` acts by the scalar `c`. -/
def scalarRep (c : ℚ) : ℚ[X] →ₐ[ℚ] Module.End ℚ ℚ := aeval (c • LinearMap.id)

/-- The nilpotent endomorphism `(a, b) ↦ (b, 0)` of `ℚ²`. -/
def nilpotentShift : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- The representations of `ℚ[X]` on `ℚ` in which `X` acts by `0` and by `1` are not isomorphic,
although their spaces are.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
theorem not_isomorphic_scalarRep_zero_one :
    ¬ AlgHom.RepresentationIsomorphic (scalarRep 0) (scalarRep 1) := by
  rintro ⟨e⟩
  have h := LinearMap.congr_fun (e.isIntertwining' X) 1
  have h1 : e.toLinearEquiv (1 : ℚ) = 0 := by simpa [scalarRep] using h.symm
  simp at h1

/-- The representation of `ℚ[X]` on `ℚ²` in which `X` acts by the nilpotent shift is not
isomorphic to the one in which `X` acts by `0`, although every element of `ℚ[X]` has the same
trace in both.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
theorem not_isomorphic_nilpotent_zero :
    ¬ AlgHom.RepresentationIsomorphic (aeval nilpotentShift)
      (aeval (0 : Module.End ℚ (ℚ × ℚ))) := by
  rintro ⟨e⟩
  have h := LinearMap.congr_fun (e.isIntertwining' X) (0, 1)
  have h1 : e.toLinearEquiv ((1, 0) : ℚ × ℚ) = 0 := by simpa [nilpotentShift] using h
  simp at h1

/-- Conjugating a representation of `ℚ[X]` by a linear isomorphism `L`, `X ↦ L ρ(X) L⁻¹`, gives an
isomorphic representation.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
theorem isomorphic_conjAlgEquiv {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V']
    [Module ℚ V'] (ρ : ℚ[X] →ₐ[ℚ] Module.End ℚ V) (L : V ≃ₗ[ℚ] V') :
    AlgHom.RepresentationIsomorphic ρ
      ((L.conjAlgEquiv ℚ : Module.End ℚ V →ₐ[ℚ] Module.End ℚ V').comp ρ) :=
  ⟨Representation.Equiv.mk L fun a => by ext v; simp [LinearEquiv.conjAlgEquiv_apply]⟩

/-- Degenerate case (a dimension mismatch): no representation of `ℚ[X]` on `ℚ` is isomorphic to a
representation of `ℚ[X]` on `ℚ × ℚ`, whatever `X` does on either side.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
theorem not_isomorphic_rat_ratProd (ρ : ℚ[X] →ₐ[ℚ] Module.End ℚ ℚ)
    (ρ' : ℚ[X] →ₐ[ℚ] Module.End ℚ (ℚ × ℚ)) : ¬ AlgHom.RepresentationIsomorphic ρ ρ' := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  simp only [Module.finrank_self, Module.finrank_prod] at h
  norm_num at h

end RepresentationIsomorphismSanity
