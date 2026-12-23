import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Decomposition.Existence

/-!
# The homomorphism of state sums of classes

When the cuts are the zero lines of bands, the tangles admissible there are those with inverse
images and the state sum of classes is invariant at the zero levels, it is the value of an algebra
homomorphism into the tensor product of the algebras of the pieces.
-/

noncomputable section

open Set Function
open scoped Manifold TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S) {R : Type*} [CommRing R] (u : Rˣ)

open scoped Classical in
/-- The state sum of classes of a chosen inverse image, zero for tangles without one. -/
def classValue (α : StatedTangle S.punctured) :
    ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u :=
  if h : ∃ β, G.IsPreimage α.toTangle β then G.classSum u α h.choose else 0

variable {G u}

/-- The chosen value is the state sum of any inverse image. -/
theorem classValue_eq {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α.toTangle β) : G.classValue u α = G.classSum u α β := by
  have h' : ∃ β, G.IsPreimage α.toTangle β := ⟨β, h⟩
  rw [classValue, dif_pos h']
  exact classSum_eq_of_isPreimage h'.choose_spec h

variable {ι : Type*} [Finite ι] {b : ι → LevelBand S.punctured}
  (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hlift : ∀ α : StatedTangle S.punctured, IsAdmissible b (fun _ => 0) α.strands →
    ∃ β, G.IsPreimage α.toTangle β)

include hb hlift

/-- Every tangle is isotopic to one with inverse images. -/
theorem exists_isIsotopic_isPreimage (α : StatedTangle S.punctured) :
    ∃ α' β, α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β := by
  obtain ⟨α', hi, ha⟩ := exists_isIsotopic_isAdmissible_zero hb α
  obtain ⟨β, hβ⟩ := hlift α' ha
  exact ⟨α', β, hi, hβ⟩

/-- State sums of classes that are invariant at the zero levels are the values of exactly one
algebra homomorphism. -/
theorem existsUnique_classHom_of_isZeroLevelInvariant [DecidableEq ι]
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hadm : ∀ (α : StatedTangle S.punctured) β, G.IsPreimage α.toTangle β →
      IsAdmissible b (fun _ => 0) α.strands)
    (hv : IsZeroLevelInvariant b hb (G.classValue u)) :
    ∃! ρ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
        ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u,
      ∀ α β, G.IsPreimage α.toTangle β →
        ρ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) = G.classSum u α β := by
  obtain ⟨g, hg⟩ := exists_invariant_of_isZeroLevelInvariant hv
  have hval : ∀ (α : StatedTangle S.punctured) β, G.IsPreimage α.toTangle β →
      g (TangleClass.mk α) = G.classSum u α β :=
    fun α β h => (hg α (hadm α β h)).trans (classValue_eq h)
  exact existsUnique_classHom hb hcuts hlift (exists_isIsotopic_isPreimage hb hlift)
    fun α α' β β' h h₁ h₂ => by
      rw [← hval α β h₁, ← hval α' β' h₂, show TangleClass.mk α = TangleClass.mk α' from
        Quotient.sound h]

end Canon.SurfaceGluing

end
