import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Twist

/-!
# The pairing of a pair of elbows with a cusp

An invertible cusp makes the elements of two elbows pair into the algebra. The swallowtails, with
the reflected cusp formed from the cusp by twisting both elbows, say that this pairing and its
twists are associative.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k}
  {M : tensorObj A A ⟶ (unit : Alg2 k)} {N : (unit : Alg2 k) ⟶ tensorObj A A}
  (C : zigzagFst M N ≅ 𝟙 A) (E : M ≅ braiding A A ≫ M) (E' : N ≅ N ≫ braiding A A)

/-- An element of the turned elbow with one of the elbow, paired through the cusp. -/
noncomputable def cuspPairing : space N →ₗ[k] space M →ₗ[k] A :=
  (zigzagEltMap M N).compr₂ (app C.hom)

lemma cuspPairing_apply (n : space N) (m : space M) :
    cuspPairing C n m = app C.hom (zigzagEltMap M N n m) := rfl

/-- The pairing is balanced over the middle strand. -/
lemma cuspPairing_balance (a : A) (n : space N) (m : space M) :
    cuspPairing C n (ract M m ((1 : A) ⊗ₜ[k] a)) =
      cuspPairing C (lact N (a ⊗ₜ[k] (1 : A)) n) m :=
  congrArg (app C.hom) (zigzagEltMap_balance a n m)

/-- The pairing is linear on the left. -/
lemma cuspPairing_lact (b : A) (n : space N) (m : space M) :
    cuspPairing C (lact N ((1 : A) ⊗ₜ[k] b) n) m = b * cuspPairing C n m :=
  (congrArg (app C.hom) (lact_zigzagEltMap b n m)).symm.trans
    ((app_lact C.hom b _).trans (lact_id b _))

/-- The pairing is linear on the right. -/
lemma cuspPairing_ract (n : space N) (m : space M) (a : A) :
    cuspPairing C n (ract M m (a ⊗ₜ[k] (1 : A))) = cuspPairing C n m * a :=
  (congrArg (app C.hom) (ract_zigzagEltMap n m a)).symm.trans
    ((app_ract C.hom _ a).trans (ract_id _ a))

/-- The pairs of elements generate the zigzag. -/
lemma zigzag_induction {motive : space (zigzagFst M N) → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (pair : ∀ n m, motive (zigzagEltMap M N n m)) (z : space (zigzagFst M N)) : motive z := by
  let _ : Gen M := genSpace M
  let _ : Gen N := genSpace N
  have hM : IsGenerating M := ⟨fun _ _ h x => lact_one M x ▸ h 1 x⟩
  have hN : IsGenerating N := ⟨fun _ _ h x => lact_one N x ▸ h 1 x⟩
  refine IsGenerating.induction (M := zigzagFst M N) zero add (fun b t => ?_) z
  obtain ⟨⟨⟨⟨⟨⟩, m, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩, n⟩, ⟨⟩⟩ := t
  show motive (lact (zigzagFst M N) b (zigzagEltMap M N n m))
  rw [lact_zigzagEltMap]
  exact pair _ _

/-- Every element of the algebra is a sum of values of the pairing. -/
lemma exists_lift_cuspPairing (a : A) :
    ∃ z, TensorProduct.lift (cuspPairing C) z = a := by
  have h : ∀ x, ∃ z, TensorProduct.lift (cuspPairing C) z = app C.hom x := fun x => by
    induction x using zigzag_induction with
    | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ x y).symm)⟩
    | pair n m => exact ⟨n ⊗ₜ[k] m, TensorProduct.lift.tmul n m⟩
  exact (app_hom_app_inv C a) ▸ h (app C.inv a)

/-- Both elbows are twisted and the zigzag is turned. -/
noncomputable abbrev turnedZigzagIso : zigzagSnd M N ≅ zigzagFst M N :=
  whiskerLeftIso (leftUnitor A).inv
      (whiskerRightIso (tensorIso E' (Iso.refl (𝟙 A))) _) ≪≫
    whiskerLeftIso (leftUnitor A).inv (whiskerLeftIso _ (whiskerLeftIso (associator A A A).hom
      (whiskerRightIso (tensorIso (Iso.refl (𝟙 A)) E) _))) ≪≫
    zigzagFlip M N

/-- An element of each elbow in the zigzag on the second strand. -/
noncomputable abbrev zigzagSndPair (m : space M) (n : space N) : space (zigzagSnd M N) :=
  letI : Gen M := genSpace M
  letI : Gen N := genSpace N
  Gen.gen (M := zigzagSnd M N) ((((⟨⟩, (⟨⟩, m)), ⟨⟩), (n, ⟨⟩)), ⟨⟩)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
-- The pasting has to be unfolded.
/-- Turning a zigzag twists both elements. -/
lemma app_turnedZigzagIso (m : space M) (n : space N) :
    app (turnedZigzagIso E E').hom (zigzagSndPair m n) =
      zigzagEltMap M N (coevTwistEquiv E' n) (evTwistEquiv E m) :=
  letI : Gen M := genSpace M
  letI : Gen N := genSpace N
  letI : GenIso E :=
    ⟨(evTwistEquiv E).toEquiv.trans (Equiv.prodPUnit _).symm, fun m => app_evTwist E m⟩
  letI : GenIso E' :=
    ⟨(coevTwistEquiv E').toEquiv.trans (Equiv.punitProd _).symm, fun n => app_coevTwist E' n⟩
  GenIso.app_gen (e := turnedZigzagIso E E') ((((⟨⟩, (⟨⟩, m)), ⟨⟩), (n, ⟨⟩)), ⟨⟩)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
-- The pasting has to be unfolded.
/-- The exchange in a swallowtail passes the outer coevaluation into the zigzag. -/
lemma app_zigzagCoevIso_pair (m : space M) (n n₀ : space N) :
    app (zigzagCoevIso M N).hom
        (cmk N (tensorHom (𝟙 A) (zigzagFst M N))
          (tmk (𝟙 A) (zigzagFst M N) (1 : A) (zigzagEltMap M N n m)) n₀) =
      cmk N (tensorHom (zigzagSnd M N) (𝟙 A))
        (tmk (zigzagSnd M N) (𝟙 A) (zigzagSndPair m n₀) (1 : A)) n :=
  letI : Gen M := genSpace M
  letI : Gen N := genSpace N
  GenIso.app_gen (e := zigzagCoevIso M N) ((⟨⟩, (((((⟨⟩, (m, ⟨⟩)), ⟨⟩), (⟨⟩, n)), ⟨⟩))), n₀)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
-- The pasting has to be unfolded.
/-- The exchange in a swallowtail passes the outer evaluation into the zigzag. -/
lemma app_zigzagEvIso_pair (m m₀ : space M) (n : space N) :
    app (zigzagEvIso M N).hom
        (cmk (tensorHom (zigzagFst M N) (𝟙 A)) M m₀
          (tmk (zigzagFst M N) (𝟙 A) (zigzagEltMap M N n m) (1 : A))) =
      cmk (tensorHom (𝟙 A) (zigzagSnd M N)) M m
        (tmk (𝟙 A) (zigzagSnd M N) (1 : A) (zigzagSndPair m₀ n)) :=
  letI : Gen M := genSpace M
  letI : Gen N := genSpace N
  GenIso.app_gen (e := zigzagEvIso M N) (m₀, ((((((⟨⟩, (m, ⟨⟩)), ⟨⟩), (⟨⟩, n)), ⟨⟩)), ⟨⟩))

/-- The value of the reflected cusp. -/
lemma app_reflectedCusp (m : space M) (n : space N) :
    app ((turnedZigzagIso E E').hom ≫ C.hom) (zigzagSndPair m n) =
      cuspPairing C (coevTwistEquiv E' n) (evTwistEquiv E m) := by
  rw [app_comp, app_turnedZigzagIso, cuspPairing_apply]

/-- The rest of a swallowtail on the coevaluation after the zigzag is born. -/
noncomputable abbrev swallowtailRest :
    N ≫ tensorHom (𝟙 A) (zigzagFst M N) ⟶ N :=
  (zigzagCoevIso M N).hom ≫
    N ◁ (tensorHom₂ ((turnedZigzagIso E E').hom ≫ C.hom) (𝟙 (𝟙 A)) ≫ (tensorId A A).hom) ≫
      (ρ_ N).hom

/-- The rest of a swallowtail on the evaluation after the zigzag is born. -/
noncomputable abbrev swallowtailEvRest :
    tensorHom (zigzagFst M N) (𝟙 A) ≫ M ⟶ M :=
  (zigzagEvIso M N).hom ≫
    (tensorHom₂ (𝟙 (𝟙 A)) ((turnedZigzagIso E E').hom ≫ C.hom) ≫ (tensorId A A).hom) ▷ M ≫
      (λ_ M).hom

set_option backward.isDefEq.respectTransparency false in
/-- The rest of a swallowtail on a pair. -/
lemma app_swallowtailRest (m : space M) (n n₀ : space N) :
    app (swallowtailRest C E E') (cmk N (tensorHom (𝟙 A) (zigzagFst M N))
        (tmk (𝟙 A) (zigzagFst M N) (1 : A) (zigzagEltMap M N n m)) n₀) =
      lact N (cuspPairing C (coevTwistEquiv E' n₀) (evTwistEquiv E m) ⊗ₜ[k] (1 : A)) n := by
  rw [app_comp, app_comp, app_zigzagCoevIso_pair, app_whiskerLeft_cmk, app_comp,
    app_rightUnitor_hom_cmk]
  refine congrArg (fun w => lact N w n) ?_
  exact (congrArg (app (tensorId A A).hom)
    (app_tensorMap_tmk ((turnedZigzagIso E E').hom ≫ C.hom) (𝟙 (𝟙 A)) _ _)).trans
      (congrArg (fun w => app (tensorId A A).hom (tmk (𝟙 A) (𝟙 A) w (1 : A)))
        (app_reflectedCusp C E E' m n₀))

set_option backward.isDefEq.respectTransparency false in
/-- The rest of a swallowtail on a pair. -/
lemma app_swallowtailEvRest (m m₀ : space M) (n : space N) :
    app (swallowtailEvRest C E E') (cmk (tensorHom (zigzagFst M N) (𝟙 A)) M m₀
        (tmk (zigzagFst M N) (𝟙 A) (zigzagEltMap M N n m) (1 : A))) =
      ract M m ((1 : A) ⊗ₜ[k] cuspPairing C (coevTwistEquiv E' n) (evTwistEquiv E m₀)) := by
  rw [app_comp, app_comp, app_zigzagEvIso_pair, app_whiskerRight_cmk, app_comp,
    app_leftUnitor_hom_cmk]
  refine congrArg (ract M m) ?_
  exact (congrArg (app (tensorId A A).hom)
    (app_tensorMap_tmk (𝟙 (𝟙 A)) ((turnedZigzagIso E E').hom ≫ C.hom) _ _)).trans
      (congrArg (fun w => app (tensorId A A).hom (tmk (𝟙 A) (𝟙 A) (1 : A) w))
        (app_reflectedCusp C E E' m₀ n))

set_option backward.isDefEq.respectTransparency false in
/-- The swallowtail on the coevaluation makes the pairing associative. -/
lemma cuspPairing_assoc_coev
    (h : (ρ_ N).inv ≫ N ◁ ((tensorId A A).inv ≫ tensorHom₂ (𝟙 (𝟙 A)) C.inv) ≫
      swallowtailRest C E E' = 𝟙 N) (m : space M) (n n₀ : space N) :
    lact N (cuspPairing C (coevTwistEquiv E' n₀) (evTwistEquiv E m) ⊗ₜ[k] (1 : A)) n =
      lact N ((1 : A) ⊗ₜ[k] cuspPairing C n m) n₀ := by
  have h₀ : n₀ = app (swallowtailRest C E E') (cmk N (tensorHom (𝟙 A) (zigzagFst M N))
      (tmk (𝟙 A) (zigzagFst M N) (1 : A) (app C.inv (1 : A))) n₀) := by
    refine ((app_id n₀).symm.trans (congrArg (fun φ => app φ n₀) h.symm)).trans ?_
    rw [app_comp, app_rightUnitor_inv, app_comp]
    refine congrArg (app (swallowtailRest C E E')) ((app_whiskerLeft_cmk _ _ _ _ _).trans ?_)
    exact congrArg (fun w => cmk N _ w n₀) (app_tensorMap_tmk (𝟙 (𝟙 A)) C.inv (1 : A) (1 : A))
  refine (app_swallowtailRest C E E' m n n₀).symm.trans ?_
  conv_rhs => rw [h₀, ← app_lact, lact_cmk]
  refine congrArg (fun w => app (swallowtailRest C E E') (cmk N _ w n₀)) ?_
  refine Eq.trans ?_
    (lact_tmk (𝟙 A) (zigzagFst M N) (1 : A) (cuspPairing C n m) (1 : A) (app C.inv (1 : A))).symm
  refine congrArg₂ (fun u v => tmk (𝟙 A) (zigzagFst M N) u v)
    ((lact_id (1 : A) (1 : A)).trans (one_mul (1 : A))).symm ?_
  refine (app_inv_app_hom C _).symm.trans ?_
  exact (congrArg (app C.inv) ((mul_one (cuspPairing C n m)).symm.trans
    (lact_id _ (1 : A)).symm)).trans (app_lact C.inv _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The swallowtail on the evaluation makes the pairing associative. -/
lemma cuspPairing_assoc_ev
    (h : (λ_ M).inv ≫ ((tensorId A A).inv ≫ tensorHom₂ C.inv (𝟙 (𝟙 A))) ▷ M ≫
      swallowtailEvRest C E E' = 𝟙 M) (m m₀ : space M) (n : space N) :
    ract M m ((1 : A) ⊗ₜ[k] cuspPairing C (coevTwistEquiv E' n) (evTwistEquiv E m₀)) =
      ract M m₀ (cuspPairing C n m ⊗ₜ[k] (1 : A)) := by
  have h₀ : m₀ = app (swallowtailEvRest C E E') (cmk (tensorHom (zigzagFst M N) (𝟙 A)) M m₀
      (tmk (zigzagFst M N) (𝟙 A) (app C.inv (1 : A)) (1 : A))) := by
    refine ((app_id m₀).symm.trans (congrArg (fun φ => app φ m₀) h.symm)).trans ?_
    rw [app_comp, app_leftUnitor_inv, app_comp]
    refine congrArg (app (swallowtailEvRest C E E')) ((app_whiskerRight_cmk _ _ _ _ _).trans ?_)
    exact congrArg (fun w => cmk _ M m₀ w) (app_tensorMap_tmk C.inv (𝟙 (𝟙 A)) (1 : A) (1 : A))
  refine (app_swallowtailEvRest C E E' m m₀ n).symm.trans ?_
  conv_rhs => rw [h₀, ← app_ract, ract_cmk]
  refine congrArg (fun w => app (swallowtailEvRest C E E') (cmk _ M m₀ w)) ?_
  refine Eq.trans ?_
    (ract_tmk (zigzagFst M N) (𝟙 A) (app C.inv (1 : A)) (1 : A) (cuspPairing C n m) (1 : A)).symm
  refine congrArg₂ (fun u v => tmk (zigzagFst M N) (𝟙 A) u v) ?_
    ((ract_id (1 : A) (1 : A)).trans (mul_one (1 : A))).symm
  refine (app_inv_app_hom C _).symm.trans ?_
  exact (congrArg (app C.inv) ((one_mul (cuspPairing C n m)).symm.trans
    (ract_id (1 : A) _).symm)).trans (app_ract C.inv _ _)

end Canon.Alg2
