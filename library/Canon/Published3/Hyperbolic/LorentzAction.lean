/-
The linear action of the isometries of hyperbolic 3-space on Minkowski space.
-/
import Canon.Lemmas.Links3.Hyperbolic.LorentzExtension

/-!
# The isometries of hyperbolic 3-space as Lorentz transformations

A linear map of Minkowski space `ℝ⁴` that keeps the form and the upper sheet induces an isometry of
hyperbolic 3-space, and every isometry, also one that reverses the orientation, is induced by
exactly one such map. So the isometry group, and with it every Kleinian group, acts linearly on
Minkowski space.

## Main definition

* `Published3.HyperboloidModel.lorentzAction`: the isomorphism from the isometry group to the
  Lorentz group.
-/

noncomputable section

open Matrix Hyperboloid

namespace Published3.HyperboloidModel

/-- The isometry of hyperbolic 3-space that a Lorentz transformation `A` induces: it carries the
point with the vector `x` to the point with the vector `A x`. -/
def isometryOfLorentz (A : lorentzGroup 3) :
    Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
  IsometryEquiv.mk'
    (fun p => ofHalfSpace.symm ⟨A.1.1 *ᵥ (ofHalfSpace p).1, (A.2.2 _).2 (ofHalfSpace p).2⟩)
    (fun p => ofHalfSpace.symm ⟨A⁻¹.1.1 *ᵥ (ofHalfSpace p).1, (A⁻¹.2.2 _).2 (ofHalfSpace p).2⟩)
    (fun p => by simp)
    (Isometry.of_dist_eq fun p q => dist_eq_of_minkowskiForm_eq (by
      rw [ofHalfSpace.apply_symm_apply, ofHalfSpace.apply_symm_apply]
      exact A.2.1 _ _))

/-- The vector of the image of a point under the isometry of a Lorentz transformation. -/
theorem ofHalfSpace_isometryOfLorentz (A : lorentzGroup 3) (p : Hyperbolic.UpperHalfSpace) :
    (ofHalfSpace (isometryOfLorentz A p)).1 = A.1.1 *ᵥ (ofHalfSpace p).1 :=
  congrArg Subtype.val (ofHalfSpace.apply_symm_apply _)

/-- The **linear action of the isometries of hyperbolic 3-space on Minkowski space**: the
isomorphism from the isometry group onto the Lorentz group that sends an isometry to the linear map
of `ℝ⁴` which it is the restriction of, when the points are seen as vectors of the hyperboloid. A
Kleinian group acts on Minkowski space by restriction.

See more: thurston-gt3m-notes p.26 ; lackenby-algorithms-3-manifold-theory p.37
Convention: isometries that reverse the orientation are included, so the group is that of all linear maps which keep the form and the upper sheet. -/
def lorentzAction :
    (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ≃* lorentzGroup 3 :=
  (MulEquiv.ofBijective
    (MonoidHom.mk' isometryOfLorentz fun A B => IsometryEquiv.ext fun p =>
      ofHalfSpace.injective <| Subtype.ext <| by
        rw [IsometryEquiv.mul_apply, ofHalfSpace_isometryOfLorentz, ofHalfSpace_isometryOfLorentz,
          ofHalfSpace_isometryOfLorentz, mulVec_mulVec]
        rfl)
    ⟨fun A B h => Subtype.ext (Units.ext (eq_of_mulVec_eq fun p => by
        rw [← ofHalfSpace_isometryOfLorentz, ← ofHalfSpace_isometryOfLorentz]
        exact congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
          (ofHalfSpace (f p)).1) h)),
      fun f => by
        obtain ⟨A, hA⟩ := exists_lorentz f
        exact ⟨A, IsometryEquiv.ext fun p => ofHalfSpace.injective (Subtype.ext
          ((ofHalfSpace_isometryOfLorentz A p).trans (hA p)))⟩⟩).symm

end Published3.HyperboloidModel
