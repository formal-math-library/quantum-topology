import Canon.Other.Proofs.Lemmas.Skein.Bigon.HalfTurn

/-!
# The standard isomorphism of the bigon algebra

The homomorphism from `O_{q²}(SL(2))` sending the four entries to the four arcs is surjective as
soon as the diagrams of parallel arcs span the bigon algebra. If it is injective as well, its
inverse is an isomorphism with the standard values on the arcs.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.exists_standardEquiv`
-/

noncomputable section

open Function

namespace Canon.Skein.BigonSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- If the homomorphism from the entries to the arcs is bijective, there is an isomorphism with
the standard values on the four arcs. -/
theorem exists_standardEquiv
    (h : Bijective (fromEntries u : CoordinateSL2 (u ^ 4) →ₐ[R] BigonSkeinAlgebra u)) :
    ∃ φ : BigonSkeinAlgebra u ≃ₐ[R] CoordinateSL2 (u ^ 4),
      ∀ ν μ : ℤˣ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ :=
  ⟨(AlgEquiv.ofBijective (fromEntries u) h).symm, fun ν μ =>
    (AlgEquiv.symm_apply_eq _).2 (fromEntries_standardEntry ν μ).symm⟩

end Canon.Skein.BigonSkeinAlgebra

end
