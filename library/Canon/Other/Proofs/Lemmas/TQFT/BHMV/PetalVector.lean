import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# The vectors of petals

Sending a matching of no points with a row of petals to the class of the petals closed by it below
the holes gives a linear map from the Temperley–Lieb morphisms into the row to the skein module of
the standard handlebody, over any ring. A class of a link depends only on its framed points, so
every link on those of the net gives the same vector.

## Main definitions

* `Canon.BHMVPlanar.petalVector`

## Main results

* `Canon.BHMVPlanar.petalVector_diagram`
-/

noncomputable section

open Set Function Bundle CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.Skein.LineKink (framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {δ : R}

variable (A δ) in
/-- The vector of a morphism from no points into a row of petals: on a matching the class of the
petals closed by it below the holes. -/
def petalVector (a : Fin g → ℕ) :
    (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) →ₗ[R]
      SkeinModule (standardHandlebodyOrientation [g]) R A :=
  (TL.basis δ 0 _).constr R fun D => SkeinModule.mk _ R A (exists_link_petalNet a D).choose

/-- A link in the handlebody is determined by its framed points in space. -/
theorem isIsotopic_of_inSpace_support_eq {L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (h : (inSpace L).support = (inSpace L').support) : L.IsIsotopic L' := by
  have hinj := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective :
      Injective (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1
  rw [inSpace, inSpace, FramedLink.support_map, FramedLink.support_map] at h
  exact FramedLink.isIsotopic_of_support_eq (hinj.image_injective h)

/-- The vector of a matching is the class of any link on the petals closed by it. -/
theorem petalVector_diagram {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D)) :
    petalVector A δ a (TL.diagram δ D) = SkeinModule.mk _ R A L := by
  rw [petalVector, ← TL.basis_apply, Module.Basis.constr_basis]
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_of_inSpace_support_eq ((exists_link_petalNet a D).choose_spec.trans hL.symm))

end Canon.BHMVPlanar

end
