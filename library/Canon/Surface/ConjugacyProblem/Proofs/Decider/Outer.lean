/-
Products and conjugates of outer classes of a surface group.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Setting

/-!
# Outer classes and composition

Composition respects the classes modulo inner automorphisms, and conjugation of classes of
elements does not see the inner automorphisms.

## Main results

* `NormalSurfaces.Conjugacy.SameOuter.mul`: composition respects the outer classes.
* `NormalSurfaces.Conjugacy.IsSmallAut.conjugator`: two small automorphisms of one outer class
  differ by an element which moves the generators boundedly.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- An inner automorphism moves past an automorphism. -/
theorem mul_conj_eq (φ : MulAut (SurfaceGroup G)) (z : SurfaceGroup G) :
    φ * MulAut.conj z = MulAut.conj (φ z) * φ := by
  refine MulEquiv.ext fun x => ?_
  simp

/-- Composition respects the outer classes. -/
theorem SameOuter.mul {φ φ' ψ ψ' : MulAut (SurfaceGroup G)} (h : SameOuter φ φ')
    (h' : SameOuter ψ ψ') : SameOuter (φ * ψ) (φ' * ψ') := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨z, rfl⟩ := h'
  refine ⟨y * φ z, ?_⟩
  rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc φ, mul_conj_eq, mul_assoc]

/-- An inner automorphism may be dropped in front. -/
theorem sameOuter_conj_mul (z : SurfaceGroup G) (φ : MulAut (SurfaceGroup G)) :
    SameOuter φ (MulAut.conj z * φ) :=
  ⟨z, rfl⟩

/-- An automorphism of the outer class carries a class where the first one carries it. -/
theorem SameOuter.isConj_apply {φ ψ : MulAut (SurfaceGroup G)} (h : SameOuter φ ψ)
    (x : SurfaceGroup G) : IsConj (φ x) (ψ x) := by
  obtain ⟨z, rfl⟩ := h
  exact isConj_iff.2 ⟨z, by simp⟩

/-- If `ψ` is `φ` followed by the conjugation by `z`, then the conjugates of the generators by
`z` are short when `φ` and `ψ` are small. -/
theorem IsSmallAut.conjugator {M N : ℕ} {φ ψ : MulAut (SurfaceGroup G)} {z : SurfaceGroup G}
    (hφ : IsSmallAut M φ) (hψ : IsSmallAut N ψ) (h : ψ = MulAut.conj z * φ)
    (x : Fin G × Fin 2) : HasLengthLE (z * PresentedGroup.of x * z⁻¹) (M * N) := by
  have := hψ.apply (hφ x).2
  rwa [h, MulAut.mul_apply, MulEquiv.apply_symm_apply, MulAut.conj_apply] at this

end NormalSurfaces.Conjugacy
