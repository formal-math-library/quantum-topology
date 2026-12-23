import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Symmetry

/-!
# The compatibility of the symmetry cells with the death of a circle

The death of a circle does not see which of its two elbows was twisted, as soon as the trace does
not see which of two paired elements was flipped.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

set_option backward.isDefEq.respectTransparency false in
/-- The cap does not see which elbow was twisted. -/
lemma symmetryCap_eq {l : A →ₗ[k] k} (hl : IsSymmetricTrace l)
    (hflip : ∀ n m, l (unitPairing S.context (S.flipInv n) m) =
      l (unitPairing S.context n (S.flip m))) :
    coevMor S.context ◁ S.evTwistIso.inv ≫ capHom S.context hl =
      (α_ (coevMor S.context) (braiding A A) (evMor S.context)).inv ≫
        S.coevTwistIso.inv ▷ evMor S.context ≫ capHom S.context hl := by
  rw [← cancel_epi (coevMor S.context ◁ S.evTwistIso.hom), ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  refine hom₂_ext fun x => ?_
  induction x using cmk_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul m n =>
    obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
    obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
    refine (app_capHom S.context hl m n).trans ?_
    simp only [app_comp, app_whiskerLeft_cmk]
    rw [app_evTwistIso, app_associator_inv_cmk, app_whiskerRight_cmk, app_coevTwistIso_inv,
      app_capHom, hflip, flip_flip]

end Canon.StellarStructure
