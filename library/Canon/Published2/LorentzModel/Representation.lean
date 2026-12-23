import Canon.Lemmas.Links2.LorentzModel

/-!
# The Lorentz representation of the isometries of hyperbolic 3-space

Every isometry of hyperbolic 3-space is the restriction to the hyperboloid model of exactly one
linear isometry of Minkowski space.

## Main definitions

* `Published2.LorentzModel.lorentzRepresentation`: the representation of the isometry group of
  hyperbolic 3-space by Lorentz transformations.
-/

noncomputable section

open Hyperbolic

namespace Published2.LorentzModel

/-- The **Lorentz representation** of the isometry group of hyperbolic 3-space: an isometry is sent
to the linear isometry of Minkowski space that restricts to it on the hyperboloid model.

See more: thurston-gt3m-notes p.26
Convention: the isometries of the upper half-space model act on the hyperboloid through `hyperboloidPoint`. -/
def lorentzRepresentation : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →*
    MinkowskiSpace.orthogonalGroup 4 where
  toFun g := (existsUnique_lorentz g).choose
  map_one' := ((existsUnique_lorentz 1).choose_spec.2 1 fun _ => rfl).symm
  map_mul' g h := ((existsUnique_lorentz (g * h)).choose_spec.2 _ fun p =>
    (congrArg _ ((existsUnique_lorentz h).choose_spec.1 p)).trans
      ((existsUnique_lorentz g).choose_spec.1 (h p))).symm

end Published2.LorentzModel

end
