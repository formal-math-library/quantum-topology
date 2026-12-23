import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Skein.Stated.Splitting

/-!
# State sums of classes as an invariant of tangles

If every tangle is isotopic to one with inverse images and the state sum of classes is invariant
under isotopy, it is an invariant of all stated tangles, multiplicative for stacking. An algebra
homomorphism with these values is unique and, for one piece, gives the only splitting homomorphism.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ}
  (hex : ∀ α : StatedTangle S.punctured, ∃ α' β, α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β)

include hex

/-- Isotopy invariant state sums of classes give a multiplicative invariant of all tangles. -/
theorem exists_classInvariant
    (hinv : ∀ α α' β β', α.IsIsotopic α' → G.IsPreimage α.toTangle β →
      G.IsPreimage α'.toTangle β' → G.classSum u α β = G.classSum u α' β') :
    ∃ U : StatedTangle S.punctured → ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u,
      (∀ α α', α.IsIsotopic α' → U α = U α') ∧
      (∀ α β, G.IsPreimage α.toTangle β → U α = G.classSum u α β) ∧
      (∀ α α', U (α.stack α') = U α * U α') ∧ U (.empty _) = 1 := by
  choose a b hab hb using hex
  have hU : ∀ α β, G.IsPreimage α.toTangle β → G.classSum u (a α) (b α) = G.classSum u α β :=
    fun α β hβ => hinv _ _ _ _ (.symm _ _ (hab α)) (hb α) hβ
  refine ⟨fun α => G.classSum u (a α) (b α),
    fun α α' h => hinv _ _ _ _ (.trans _ _ _ (.symm _ _ (hab α)) (.trans _ _ _ h (hab α')))
      (hb α) (hb α'), hU, fun α α' => ?_, ?_⟩
  · exact (hinv _ _ _ _ (.trans _ _ _ (.symm _ _ (hab (α.stack α')))
      (StatedTangle.isIsotopic_stack (hab α) (hab α'))) (hb _)
      (IsPreimage.stack (hb α) (hb α') (fun _ _ => 1) fun _ _ => 1)).trans
      (classSum_stack (β := fun k => ⟨b α k, fun _ => 1⟩) (β' := fun k => ⟨b α' k, fun _ => 1⟩))
  · exact (hU _ _ isPreimage_empty).trans classSum_empty

/-- A homomorphism is determined by its values on tangles with inverse images. -/
theorem algHom_ext_of_isPreimage {B : Type*} [Ring B] [Algebra R B]
    {f g : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R] B}
    (h : ∀ (α : StatedTangle S.punctured) β, G.IsPreimage α.toTangle β →
      f (StatedSkeinAlgebra.mk S.puncturedOrientation u α) =
        g (StatedSkeinAlgebra.mk S.puncturedOrientation u α)) : f = g :=
  StatedSkeinAlgebra.algHom_ext fun α => by
    obtain ⟨α', β, hi, hβ⟩ := hex α
    rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic hi, h α' β hβ]

/-- A homomorphism with the state sums of classes as values gives the only splitting homomorphism
of a gluing with one piece. -/
theorem existsUnique_isSplittingHom {k : Fin G.numPieces} (hk : ∀ j, j = k)
    (ρ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
      ⨂[R] j, StatedSkeinAlgebra (G.piece j).puncturedOrientation u)
    (hρ : ∀ α β, G.IsPreimage α.toTangle β →
      ρ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) = G.classSum u α β) :
    ∃! θ, G.IsSplittingHom k u θ := by
  refine ⟨(G.onePieceHom u k hk).comp ρ, ⟨hk, fun α β hβ => ?_⟩, fun θ hθ => ?_⟩
  · rw [AlgHom.comp_apply, hρ α β hβ, onePieceHom_classSum]
  · exact algHom_ext_of_isPreimage hex fun α β hβ => by
      rw [hθ.2 α β hβ, AlgHom.comp_apply, hρ α β hβ, onePieceHom_classSum]

end Canon.SurfaceGluing

end
