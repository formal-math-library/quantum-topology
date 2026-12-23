import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Elbows
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# The symmetries of the elbows of a stellar algebra

The involution of a stellar algebra on the bimodule of its context exchanges the two factors of
`A ⊗ A`, so it is an isomorphism between each elbow and the same elbow composed with the braiding.
Applied twice, these isomorphisms give the syllepsis.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- `flip` exchanges the two factors of `A ⊗ A`. -/
lemma flip_evAct (p : A ⊗[k] A) (m : space S.context.hom) :
    S.flip (evAct S.context p m) =
      evAct S.context (Algebra.TensorProduct.comm k A A p) (S.flip m) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul a b =>
    rw [Algebra.TensorProduct.comm_tmul, evAct_tmul, evAct_tmul, flip_lact, flip_ract, ract_lact]

/-- `flipInv` exchanges the two factors of `A ⊗ A`. -/
lemma flipInv_coevAct (p : A ⊗[k] A) (n : space S.context.inv) :
    S.flipInv (coevAct S.context p n) =
      coevAct S.context (Algebra.TensorProduct.comm k A A p) (S.flipInv n) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul a b =>
    rw [Algebra.TensorProduct.comm_tmul, coevAct_tmul, coevAct_tmul, flipInv_lact, flipInv_ract,
      ract_lact]

/-- Acting by a product is acting by its factors in turn. -/
lemma evAct_mul (p q : A ⊗[k] A) (m : space S.context.hom) :
    evAct S.context (p * q) m = evAct S.context q (evAct S.context p m) :=
  ract_mul (evMor S.context) (evElt S.context m) p q

/-- Acting by a product is acting by its factors in turn. -/
lemma coevAct_mul (p q : A ⊗[k] A) (n : space S.context.inv) :
    coevAct S.context (p * q) n = coevAct S.context p (coevAct S.context q n) :=
  lact_mul (coevMor S.context) p q (coevElt S.context n)

/-- The unit of `A ⊗ A` acts as the identity. -/
lemma evAct_one (m : space S.context.hom) : evAct S.context 1 m = m :=
  ract_one (evMor S.context) (evElt S.context m)

/-- The unit of `A ⊗ A` acts as the identity. -/
lemma coevAct_one (n : space S.context.inv) : coevAct S.context 1 n = n :=
  lact_one (coevMor S.context) (coevElt S.context n)

/-- An element of `A ⊗ A` moves from the elbow across the braiding, exchanging its factors. -/
lemma cmk_evAct (p y : A ⊗[k] A) (m : space S.context.hom) :
    cmk (braiding A A) (evMor S.context) (evElt S.context (evAct S.context p m)) y =
      cmk (braiding A A) (evMor S.context) (evElt S.context m) (p * y : A ⊗[k] A) :=
  cmk_ract (braiding A A) (evMor S.context) (evElt S.context m) p y

/-- An element of `A ⊗ A` moves from the turned elbow across the braiding, exchanging its
factors. -/
lemma cmk_coevAct (p y : A ⊗[k] A) (n : space S.context.inv) :
    cmk (coevMor S.context) (braiding A A) y (coevElt S.context (coevAct S.context p n)) =
      cmk (coevMor S.context) (braiding A A)
        (y * Algebra.TensorProduct.comm k A A p : A ⊗[k] A) (coevElt S.context n) :=
  (cmk_ract (coevMor S.context) (braiding A A) y p (coevElt S.context n)).symm

/-- An element of the elbow, flipped, beside the unit of the braiding. -/
noncomputable def evTwist :
    space S.context.hom →ₗ[k] space (braiding A A ≫ evMor S.context) :=
  ((cmk (braiding A A) (evMor S.context)).flip (pt (braiding (B := Alg2 k) A A))).comp
    ((evElt S.context).toLinearMap.comp S.flip)

lemma evTwist_apply (m : space S.context.hom) :
    S.evTwist m = cmk (braiding A A) (evMor S.context)
      (evElt S.context (S.flip m)) (1 : A ⊗[k] A) := rfl

/-- Flip, then act by the exchanged factors. -/
noncomputable def evTwistBilin :
    space S.context.hom →ₗ[k] A ⊗[k] A →ₗ[k] space S.context.hom :=
  (evAct S.context).flip.compl₁₂ S.flip (Algebra.TensorProduct.comm k A A).toLinearMap

lemma evTwistBilin_apply (m : space S.context.hom) (y : A ⊗[k] A) :
    S.evTwistBilin m y = evAct S.context (Algebra.TensorProduct.comm k A A y) (S.flip m) := rfl

lemma evTwistBilin_balanced (m : space S.context.hom) (b y : A ⊗[k] A) :
    S.evTwistBilin (evAct S.context b m) y = S.evTwistBilin m (b * y) := by
  rw [evTwistBilin_apply, evTwistBilin_apply, flip_evAct, map_mul, evAct_mul]

/-- Back from the composite with the braiding. -/
noncomputable def evTwistInv :
    space (braiding A A ≫ evMor S.context) →ₗ[k] space S.context.hom :=
  cdesc (f := braiding A A) (g := evMor S.context) S.evTwistBilin
    fun m b y => S.evTwistBilin_balanced m b y

lemma evTwistInv_cmk (m : space S.context.hom) (y : A ⊗[k] A) :
    S.evTwistInv (cmk (braiding A A) (evMor S.context) (evElt S.context m) y) =
      evAct S.context (Algebra.TensorProduct.comm k A A y) (S.flip m) :=
  cdesc_cmk (braiding A A) (evMor S.context) S.evTwistBilin _ _ _

lemma evTwistInv_evTwist (m : space S.context.hom) : S.evTwistInv (S.evTwist m) = m := by
  rw [evTwist_apply, evTwistInv_cmk, map_one, evAct_one, flip_flip]

lemma evTwist_evTwistInv_cmk (m : space S.context.hom) (y : A ⊗[k] A) :
    S.evTwist (S.evTwistInv (cmk (braiding A A) (evMor S.context) (evElt S.context m) y)) =
      cmk (braiding A A) (evMor S.context) (evElt S.context m) y := by
  rw [evTwistInv_cmk, evTwist_apply, flip_evAct, flip_flip, cmk_evAct, mul_one]
  exact congrArg (cmk (braiding A A) (evMor S.context) (evElt S.context m))
    ((Algebra.TensorProduct.comm k A A).apply_symm_apply y)

lemma evTwist_evAct (m : space S.context.hom) (p : A ⊗[k] A) :
    S.evTwist (evAct S.context p m) = ract (braiding A A ≫ evMor S.context) (S.evTwist m) p := by
  rw [evTwist_apply, evTwist_apply, flip_evAct, cmk_evAct]
  refine (congrArg (cmk (braiding A A) (evMor S.context) _) ?_).trans
    (ract_cmk (braiding A A) (evMor S.context) _ _ p).symm
  exact (mul_one (Algebra.TensorProduct.comm k A A p)).trans
    (one_mul (Algebra.TensorProduct.comm k A A p)).symm

lemma evTwist_lact (c : k) (m : space S.context.hom) :
    S.evTwist (c • m) = lact (braiding A A ≫ evMor S.context) c (S.evTwist m) := by
  rw [map_smul, evTwist_apply]
  exact ((lact_cmk (braiding A A) (evMor S.context) c _ _).trans
    (LinearMap.map_smul₂ (cmk (braiding A A) (evMor S.context)) c _ _)).symm

/-- The involution of a stellar algebra as an isomorphism between the elbow and the elbow composed
with the braiding. -/
noncomputable def evTwistIso : evMor S.context ≅ braiding A A ≫ evMor S.context :=
  isoMk (LinearEquiv.ofLinearMap S.evTwist S.evTwistInv
    (cmk_ext _ _ S.evTwist_evTwistInv_cmk) (LinearMap.ext S.evTwistInv_evTwist))
    S.evTwist_lact S.evTwist_evAct

/-- The isomorphism flips an element and puts the unit beside it. -/
lemma app_evTwistIso (m : space S.context.hom) :
    app S.evTwistIso.hom (evElt S.context m) = cmk (braiding A A) (evMor S.context)
      (evElt S.context (S.flip m)) (pt (braiding (B := Alg2 k) A A)) := rfl

/-- An element of the turned elbow, flipped, beside the unit of the braiding. -/
noncomputable def coevTwist :
    space S.context.inv →ₗ[k] space (coevMor S.context ≫ braiding A A) :=
  (cmk (coevMor S.context) (braiding A A) (pt (braiding (B := Alg2 k) A A))).comp
    ((coevElt S.context).toLinearMap.comp S.flipInv)

lemma coevTwist_apply (n : space S.context.inv) :
    S.coevTwist n = cmk (coevMor S.context) (braiding A A)
      (1 : A ⊗[k] A) (coevElt S.context (S.flipInv n)) := rfl

lemma coevTwistBilin_balanced (y b : A ⊗[k] A) (n : space S.context.inv) :
    coevAct S.context (y * Algebra.TensorProduct.comm k A A b) (S.flipInv n) =
      coevAct S.context y (S.flipInv (coevAct S.context b n)) := by
  rw [flipInv_coevAct, coevAct_mul]

/-- Back from the composite with the braiding: flip, then act. -/
noncomputable def coevTwistInv :
    space (coevMor S.context ≫ braiding A A) →ₗ[k] space S.context.inv :=
  cdesc (f := coevMor S.context) (g := braiding A A) ((coevAct S.context).compl₂ S.flipInv)
    fun y b n => S.coevTwistBilin_balanced y b n

lemma coevTwistInv_cmk (y : A ⊗[k] A) (n : space S.context.inv) :
    S.coevTwistInv (cmk (coevMor S.context) (braiding A A) y (coevElt S.context n)) =
      coevAct S.context y (S.flipInv n) :=
  cdesc_cmk (coevMor S.context) (braiding A A) ((coevAct S.context).compl₂ S.flipInv) _ _ _

lemma coevTwistInv_coevTwist (n : space S.context.inv) :
    S.coevTwistInv (S.coevTwist n) = n := by
  rw [coevTwist_apply, coevTwistInv_cmk, coevAct_one, flipInv_flipInv]

lemma coevTwist_coevTwistInv_cmk (y : A ⊗[k] A) (n : space S.context.inv) :
    S.coevTwist (S.coevTwistInv (cmk (coevMor S.context) (braiding A A) y (coevElt S.context n))) =
      cmk (coevMor S.context) (braiding A A) y (coevElt S.context n) := by
  rw [coevTwistInv_cmk, coevTwist_apply, flipInv_coevAct, flipInv_flipInv, cmk_coevAct, one_mul]
  exact congrArg (fun q => cmk (coevMor S.context) (braiding A A) q (coevElt S.context n))
    ((Algebra.TensorProduct.comm k A A).apply_symm_apply y)

lemma coevTwist_coevAct (p : A ⊗[k] A) (n : space S.context.inv) :
    S.coevTwist (coevAct S.context p n) =
      lact (coevMor S.context ≫ braiding A A) p (S.coevTwist n) := by
  rw [coevTwist_apply, coevTwist_apply, flipInv_coevAct, cmk_coevAct]
  refine (congrArg (fun q => cmk (coevMor S.context) (braiding A A) q _) ?_).trans
    (lact_cmk (coevMor S.context) (braiding A A) p _ _).symm
  exact ((one_mul _).trans ((Algebra.TensorProduct.comm k A A).apply_symm_apply p)).trans
    (mul_one p).symm

lemma coevTwist_ract (n : space S.context.inv) (c : k) :
    S.coevTwist (c • n) = ract (coevMor S.context ≫ braiding A A) (S.coevTwist n) c := by
  rw [map_smul, coevTwist_apply]
  exact ((ract_cmk (coevMor S.context) (braiding A A) _ _ c).trans
    (map_smul (cmk (coevMor S.context) (braiding A A) _) c _)).symm

/-- The involution of a stellar algebra as an isomorphism between the turned elbow and that elbow
composed with the braiding. -/
noncomputable def coevTwistIso : coevMor S.context ≅ coevMor S.context ≫ braiding A A :=
  isoMk (LinearEquiv.ofLinearMap S.coevTwist S.coevTwistInv
    (cmk_ext _ _ S.coevTwist_coevTwistInv_cmk) (LinearMap.ext S.coevTwistInv_coevTwist))
    S.coevTwist_coevAct S.coevTwist_ract

/-- The isomorphism flips an element and puts the unit beside it. -/
lemma app_coevTwistIso (n : space S.context.inv) :
    app S.coevTwistIso.hom (coevElt S.context n) = cmk (coevMor S.context) (braiding A A)
      (pt (braiding (B := Alg2 k) A A)) (coevElt S.context (S.flipInv n)) := rfl

noncomputable instance genIsoEvTwistIso : GenIso S.evTwistIso where
  map :=
    { toFun := fun m => (S.flip m, PUnit.unit)
      invFun := fun x => S.flip x.1
      left_inv := S.flip_flip
      right_inv := fun x => Prod.ext (S.flip_flip x.1) rfl }
  app_gen m := S.app_evTwistIso m

noncomputable instance genIsoCoevTwistIso : GenIso S.coevTwistIso where
  map :=
    { toFun := fun n => (PUnit.unit, S.flipInv n)
      invFun := fun x => S.flipInv x.2
      left_inv := S.flipInv_flipInv
      right_inv := fun x => Prod.ext rfl (S.flipInv_flipInv x.2) }
  app_gen n := S.app_coevTwistIso n

/-- The inverse of the isomorphism flips back. -/
lemma app_evTwistIso_inv (m : space S.context.hom) :
    app S.evTwistIso.inv (cmk (braiding A A) (evMor S.context) (evElt S.context m)
      (pt (braiding (B := Alg2 k) A A))) = evElt S.context (S.flip m) :=
  app_inv_gen S.evTwistIso (m, PUnit.unit)

/-- The inverse of the isomorphism flips back. -/
lemma app_coevTwistIso_inv (n : space S.context.inv) :
    app S.coevTwistIso.inv (cmk (coevMor S.context) (braiding A A)
      (pt (braiding (B := Alg2 k) A A)) (coevElt S.context n)) =
      coevElt S.context (S.flipInv n) :=
  app_inv_gen S.coevTwistIso (PUnit.unit, n)

/-- Turning the elbow twice is the syllepsis. -/
lemma evTwistIso_twice :
    S.evTwistIso.hom ≫ braiding A A ◁ S.evTwistIso.hom =
      (Bord2.evBraidTwice (evMor S.context)).hom :=
  hom₂_ext fun m => by
    refine (GenIso.app_gen (e := S.evTwistIso ≪≫ whiskerLeftIso (braiding A A) S.evTwistIso)
      m).trans ((congrArg Gen.gen ?_).trans
        (GenIso.app_gen (e := Bord2.evBraidTwice (evMor S.context)) m).symm)
    exact Prod.ext (Prod.ext (S.flip_flip m) rfl) rfl

/-- Turning the turned elbow twice is the syllepsis. -/
lemma coevTwistIso_twice :
    S.coevTwistIso.hom ≫ S.coevTwistIso.hom ▷ braiding A A =
      (Bord2.coevBraidTwice (coevMor S.context)).hom :=
  hom₂_ext fun n => by
    refine (GenIso.app_gen (e := S.coevTwistIso ≪≫ whiskerRightIso S.coevTwistIso (braiding A A))
      n).trans ((congrArg Gen.gen ?_).trans
        (GenIso.app_gen (e := Bord2.coevBraidTwice (coevMor S.context)) n).symm)
    exact Prod.ext rfl (Prod.ext rfl (S.flipInv_flipInv n))

end Canon.StellarStructure
