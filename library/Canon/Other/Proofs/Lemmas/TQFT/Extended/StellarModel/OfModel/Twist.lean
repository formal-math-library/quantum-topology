import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Elbows

/-!
# Twists of elbows in the Morita bicategory

An isomorphism of an elbow with the same elbow composed with the braiding is a linear bijection of
its elements exchanging the two factors; if two of them make the syllepsis it is an involution.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k}

section Ev

variable {M : tensorObj A A ⟶ (unit : Alg2 k)} (E : M ≅ braiding A A ≫ M)

/-- The bijection of the elements of an elbow underlying a twist. -/
noncomputable def evTwistEquiv : space M ≃ₗ[k] space M :=
  appEquiv E ≪≫ₗ turnEv M

lemma app_evTwist (m : space M) :
    app E.hom m = cmk (braiding A A) M (evTwistEquiv E m) (pt (braiding (B := Alg2 k) A A)) :=
  ((turnEv M).symm_apply_apply _).symm

/-- A twist exchanges the two factors. -/
lemma evTwistEquiv_ract (m : space M) (w : A ⊗[k] A) :
    evTwistEquiv E (ract M m w) =
      ract M (evTwistEquiv E m) (Algebra.TensorProduct.comm k A A w) :=
  (congrArg (turnEv M) (app_ract E.hom m w)).trans (turnEv_ract M _ w)

/-- A twist whose square is the syllepsis is an involution. -/
lemma evTwistEquiv_evTwistEquiv
    (h : E.hom ≫ braiding A A ◁ E.hom = (evBraidTwice M).hom) (m : space M) :
    evTwistEquiv E (evTwistEquiv E m) = m := by
  let _ : Gen M := genSpace M
  have hl : app (E.hom ≫ braiding A A ◁ E.hom) m =
      cmk (braiding A A) (braiding A A ≫ M)
        (cmk (braiding A A) M (evTwistEquiv E (evTwistEquiv E m))
          (pt (braiding (B := Alg2 k) A A)))
        (pt (braiding (B := Alg2 k) A A)) := by
    rw [app_comp, app_evTwist]
    exact (app_whiskerLeft_cmk _ _ _ _ _).trans
      (congrArg (fun x => cmk (braiding A A) (braiding A A ≫ M) x _) (app_evTwist E _))
  have hr : app (evBraidTwice M).hom m =
      cmk (braiding A A) (braiding A A ≫ M)
        (cmk (braiding A A) M m (pt (braiding (B := Alg2 k) A A)))
        (pt (braiding (B := Alg2 k) A A)) :=
    GenIso.app_gen (e := evBraidTwice M) m
  have := congrArg (turnEv (braiding A A ≫ M)) (hl.symm.trans (h ▸ hr))
  rw [turnEv_cmk, turnEv_cmk] at this
  exact (turnEv M).symm.injective this

end Ev

section Coev

variable {N : (unit : Alg2 k) ⟶ tensorObj A A} (E : N ≅ N ≫ braiding A A)

/-- The bijection of the elements of a turned elbow underlying a twist. -/
noncomputable def coevTwistEquiv : space N ≃ₗ[k] space N :=
  appEquiv E ≪≫ₗ turnCoev N

lemma app_coevTwist (n : space N) :
    app E.hom n = cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A)) (coevTwistEquiv E n) :=
  ((turnCoev N).symm_apply_apply _).symm

/-- A twist exchanges the two factors. -/
lemma coevTwistEquiv_lact (w : A ⊗[k] A) (n : space N) :
    coevTwistEquiv E (lact N w n) =
      lact N (Algebra.TensorProduct.comm k A A w) (coevTwistEquiv E n) :=
  (congrArg (turnCoev N) (app_lact E.hom w n)).trans (turnCoev_lact N w _)

/-- A twist whose square is the syllepsis is an involution. -/
lemma coevTwistEquiv_coevTwistEquiv
    (h : E.hom ≫ E.hom ▷ braiding A A = (coevBraidTwice N).hom) (n : space N) :
    coevTwistEquiv E (coevTwistEquiv E n) = n := by
  let _ : Gen N := genSpace N
  have hl : app (E.hom ≫ E.hom ▷ braiding A A) n =
      cmk (N ≫ braiding A A) (braiding A A) (pt (braiding (B := Alg2 k) A A))
        (cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A))
          (coevTwistEquiv E (coevTwistEquiv E n))) := by
    rw [app_comp, app_coevTwist]
    exact (app_whiskerRight_cmk _ _ _ _ _).trans
      (congrArg (cmk (N ≫ braiding A A) (braiding A A) _) (app_coevTwist E _))
  have hr : app (coevBraidTwice N).hom n =
      cmk (N ≫ braiding A A) (braiding A A) (pt (braiding (B := Alg2 k) A A))
        (cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A)) n) :=
    GenIso.app_gen (e := coevBraidTwice N) n
  have := congrArg (turnCoev (N ≫ braiding A A)) (hl.symm.trans (h ▸ hr))
  rw [turnCoev_cmk_pt, turnCoev_cmk_pt] at this
  exact (turnCoev N).symm.injective this

end Coev

end Canon.Alg2
