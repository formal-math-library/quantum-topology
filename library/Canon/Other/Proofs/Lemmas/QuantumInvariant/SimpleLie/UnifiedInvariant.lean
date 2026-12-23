import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BottomTanglePresentations
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Extension
import Canon.Other.Proofs.Lemmas.QuantumGroup.NormalisedSimple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TangleValue

/-!
# The element of the Habiro ring of an integral homology sphere

An integral homology sphere has a presentation by a bottom tangle with zero linking matrix, and
the twist value of the universal invariant of that tangle comes from an element of the Habiro ring
whose values at the roots in `Z'_g` are the invariants of the sphere.

## Main results

* `Canon.FormalQuantumGroup.exists_isStandardData`
* `Canon.ClosedOrientedManifold.exists_habiroRing_forall_isLieWRTInvariant`
-/

noncomputable section

namespace Canon

open FormalQuantumGroup

variable {I : Type} [Fintype I] {D : CartanDatum I}

namespace FormalQuantumGroup

omit [Fintype I] in
/-- A normalised simple datum has standard data over `ℂ`. -/
theorem exists_isStandardData (hD : D.IsNormalisedSimple) :
    ∃ (d : I → ℂˣ) (w : List I), IsStandardData D d w := by
  obtain ⟨i⟩ := hD.1.2.1
  obtain ⟨u, hu⟩ := hD.1.1.exists_isLongestWord_cons i
  exact ⟨fun j ↦ Units.mk0 (D.d j : ℂ) (by exact_mod_cast (D.d_pos j).ne'), _, hD.1,
    hD.exists_d_eq_one, hu, fun j ↦ rfl⟩

end FormalQuantumGroup

/-- An integral homology sphere has an element of the Habiro ring whose values at the roots in
`Z'_g` are its invariants. -/
theorem ClosedOrientedManifold.exists_habiroRing_forall_isLieWRTInvariant
    (hD : D.IsNormalisedSimple) (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) :
    ∃ J : HabiroRing ℤ, ∀ (ζ : ℂˣ) (hξ : IsOfFinOrder ((ζ : ℂ) ^ (2 * D.connectionIndex))),
      D.IsWRTRoot ζ → M.IsLieWRTInvariant D ζ
        (HabiroRing.eval ((ζ : ℂ) ^ (2 * D.connectionIndex)) hξ J) := by
  classical
  obtain ⟨d, w, h⟩ := exists_isStandardData hD
  obtain ⟨n, T, ε, L, hT, hL⟩ := M.exists_isFramedPresentation_isPresentedBy hM
  obtain ⟨J, -, hJ⟩ := h.exists_habiroRing_twistValue hD T ε L hT
  exact ⟨J, fun ζ hξ ↦ hJ M ζ hξ hL⟩

end Canon

end
