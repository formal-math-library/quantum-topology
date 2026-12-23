import Canon.Lemmas.ComplementaryLemmas.DirectImage.Conjugate
import Canon.Lemmas.ComplementaryLemmas.DirectImage.Line
import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineVolume
import Canon.RepresentationTheory.GeometricLanglands.Satake.PerverseSheaf

/-!
# Tests for the direct image of the functions as a D-module
-/

namespace ComplementaryLemmas.DirectImage

open Algebra CategoryTheory Polynomial

universe u

section smooth

variable {k A A' : Type u} [Field k] [CharZero k] [CommRing A] [CommRing A'] [Algebra k A]
  [Algebra k A'] [FormallySmooth k A] [FiniteType k A] [FormallySmooth k A'] [FiniteType k A']

/-- The direct image of the functions depends on the map alone, and not on the volume forms. -/
theorem nonempty_distributionDModule_iso (φ : A →ₐ[k] A') (s t : SideChange k A)
    (s' t' : SideChange k A') :
    Nonempty (distributionDModule s s' φ ≅ distributionDModule t t' φ) := by
  obtain ⟨u, hu⟩ := s.isFormalAdjoint.exists_unit t.isFormalAdjoint
    (fun a => s.adjoint_of_mul a _ fun _ => rfl) fun a => t.adjoint_of_mul a _ fun _ => rfl
  obtain ⟨w, hw⟩ := s'.isFormalAdjoint.exists_unit t'.isFormalAdjoint
    (fun a => s'.adjoint_of_mul a _ fun _ => rfl) fun a => t'.adjoint_of_mul a _ fun _ => rfl
  exact ⟨(directImageConjugate hw hu φ).app _⟩

/-- Along the identity the direct image of the functions is the module of functions. -/
theorem nonempty_distributionDModule_id (s t : SideChange k A) :
    Nonempty (distributionDModule s t (AlgHom.id k A) ≅ functionModule k A) := by
  obtain ⟨u, hu⟩ := t.isFormalAdjoint.exists_unit s.isFormalAdjoint
    (fun a => t.adjoint_of_mul a _ fun _ => rfl) fun a => s.adjoint_of_mul a _ fun _ => rfl
  obtain ⟨i⟩ := nonempty_directImage_id_iso t s u hu
  exact ⟨i.app _⟩

end smooth

/-- Along the map from the line to the point the direct image of the functions is zero, in degree
zero: every polynomial is a derivative. -/
theorem isZero_distributionDModule_line {k : Type u} [Field k] [CharZero k] (t : SideChange k k)
    (s : SideChange k k[X]) : Limits.IsZero (distributionDModule t s (ofId k k[X])) :=
  isZero_directImage_line t (s.isFormalAdjoint.apply_dOp fun a => s.adjoint_of_mul a _ fun _ => rfl)

end ComplementaryLemmas.DirectImage
