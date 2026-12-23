import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassInvariant
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Invariant

/-!
# The homomorphism to the tensor product of the algebras of the pieces

When every stated tangle is isotopic to one with an inverse image in the pieces of a cut surface and
the state sum of classes does not change under isotopy, it is the value of exactly one algebra
homomorphism of stated skein algebras into the tensor product over the pieces. For pieces that are
ideal triangles this is the triangular decomposition.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.SurfaceGluing

open Skein StatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] {G : SurfaceGluing S} {u : Rˣ}

/-- When the cuts are zero lines of bands, tangles admissible there have inverse images and the
state sum of classes does not change under isotopy, the sum is the value of exactly one algebra
homomorphism. -/
theorem existsUnique_classHom {ι : Type*} [Finite ι] {b : ι → LevelBand S.punctured}
    (hb : Pairwise (Function.onFun Disjoint fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hlift : ∀ α : StatedTangle S.punctured, IsAdmissible b (fun _ => 0) α.strands →
      ∃ β, G.IsPreimage α.toTangle β)
    (hex : ∀ α : StatedTangle S.punctured, ∃ α' β, α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β)
    (hinv : ∀ α α' β β', α.IsIsotopic α' → G.IsPreimage α.toTangle β →
      G.IsPreimage α'.toTangle β' → classSum G u α β = classSum G u α' β') :
    ∃! ρ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
        ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u,
      ∀ α β, G.IsPreimage α.toTangle β →
        ρ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) = classSum G u α β := by
  obtain ⟨U, hU, hpre, hmul, hone⟩ := exists_classInvariant hex hinv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := classInvariant_relations hb hcuts hlift u hU hpre
  obtain ⟨ρ, hρ, -⟩ := existsUnique_algHom (o := S.puncturedOrientation) (u := u) U
    (fun α α' h => hU α α' (.rel _ _ h)) hone hmul h₁ h₂ h₃ h₄ h₅
  exact ⟨ρ, fun α β h => (hρ α).trans (hpre α β h), fun ρ' hρ' =>
    algHom_ext_of_isPreimage hex fun α β h => by rw [hρ' α β h, hρ α, hpre α β h]⟩

/-- A triangular decomposition is unique. -/
theorem IsTriangularDecomposition.unique
    (hex : ∀ α : StatedTangle S.punctured, ∃ α' β, α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β)
    {ρ ρ' : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
      ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u}
    (h : G.IsTriangularDecomposition u ρ) (h' : G.IsTriangularDecomposition u ρ') : ρ = ρ' :=
  algHom_ext_of_isPreimage hex fun α β hβ => (h.2 α β hβ).trans (h'.2 α β hβ).symm

end Canon.SurfaceGluing

end
