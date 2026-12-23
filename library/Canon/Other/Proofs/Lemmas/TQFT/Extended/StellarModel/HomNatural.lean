import Canon.Other.Proofs.Algebra.MoritaBicategory.TensorTransfer
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Cusp
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomSquares

/-!
# The squares of a morphism commute with the Morse, cusp and symmetry cells

Evaluated on names of pure tensors, the squares of a morphism of stellar algebras carry each cell of
the model of the source to that of the target.
-/

universe u

namespace Canon.StellarHom

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B : Alg2 k} {S : StellarStructure A} {T : StellarStructure B}
  (f : StellarHom S T) {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) {l' : B →ₗ[k] k}
  (hl' : IsSymmetricTrace l')

/-- The identity square of the unit exchanges the two scalars. -/
lemma app_idSquare_unit (c : k) :
    app (BicatSquare.id (𝟙 (unit : Alg2 k))).hom
        (cmk (𝟙 (unit : Alg2 k)) (𝟙 (unit : Alg2 k)) c (1 : k)) =
      cmk (𝟙 (unit : Alg2 k)) (𝟙 (unit : Alg2 k)) (1 : k) c := by
  have h := app_leftUnitor_hom_cmk (𝟙 (unit : Alg2 k)) (1 : k) c
  refine (congrArg (app (λ_ (𝟙 (unit : Alg2 k))).inv)
    (app_rightUnitor_hom_cmk (𝟙 (unit : Alg2 k)) c (1 : k))).trans ?_
  refine Eq.trans ?_ (app_inv_app_hom (λ_ _) _)
  refine congrArg (app (λ_ _).inv) (Eq.trans ?_ h.symm)
  exact (lact_id (A := unitAlg k) c 1).trans
      ((mul_comm c (1 : k)).trans (ract_id (A := unitAlg k) 1 c).symm)

/-- The squares carry the death of a circle to the death of a circle. -/
lemma cap_natural (h : ∀ m n, l' (counitPairing f.context m n) = l (unitPairing f.context n m)) :
    𝟙 (unit : Alg2 k) ◁ capHom T.context hl' ≫ (BicatSquare.id (𝟙 (unit : Alg2 k))).hom =
      (BicatSquare.paste f.coevSquare f.evSquare).hom ≫
        capHom S.context hl ▷ 𝟙 (unit : Alg2 k) := by
  let := f.genEv; let := f.genCoev; let := f.genHom
  have := f.isGenerating_genEv; have := f.isGenerating_genCoev
  let := f.genMapEvIso; let := f.genIsoCoevIso
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨⟨y, m, x⟩, p, n, q⟩, ⟨⟩⟩ := t
  rw [app_comp, app_comp, GenMap.app_gen (φ := (BicatSquare.paste f.coevSquare f.evSquare).hom)]
  refine (congrArg (app (BicatSquare.id (𝟙 (unit : Alg2 k))).hom)
    ((app_whiskerLeft_cmk _ _ _ _ _).trans (congrArg (fun z => cmk _ _ z _)
      (app_capHom T.context hl' _ _)))).trans (Eq.trans ?_
      ((app_whiskerRight_cmk _ _ _ _ _).trans (congrArg (cmk _ _ _)
        (app_capHom S.context hl _ _))).symm)
  have key : l' (unitPairing T.context
      (app f.iso.invIso.hom (transferMkInv f.context S.context p n q))
      (app f.iso.homIso.hom (transferMk f.context S.context y m x))) =
    l (unitPairing S.context n (evAct S.context
      (unitPairing f.context x p ⊗ₜ unitPairing f.context y q) m)) := by
    rw [unitPairing_equivalenceIso, unitPairing_transferContext, h, unitPairing_ract, evAct_tmul,
      ← unitPairing_balance, unitPairing_ract, hl]
  show app (BicatSquare.id (𝟙 (unit : Alg2 k))).hom
      (cmk (𝟙 (unit : Alg2 k)) (𝟙 (unit : Alg2 k)) (l' (unitPairing T.context
        (app f.iso.invIso.hom (transferMkInv f.context S.context p n q))
        (app f.iso.homIso.hom (transferMk f.context S.context y m x)))) (1 : k)) =
    cmk (𝟙 (unit : Alg2 k)) (𝟙 (unit : Alg2 k)) (1 : k) (l (unitPairing S.context n (evAct S.context
      (unitPairing f.context x p ⊗ₜ unitPairing f.context y q) m)))
  rw [key]
  exact app_idSquare_unit _


/-- The isomorphism with the conjugate of the target exchanges the outer elements of a triple. -/
lemma flip_homIso (y : space f.context.inv) (m : space S.context.hom) (x : space f.context.inv) :
    T.flip (app f.iso.homIso.hom (transferMk f.context S.context y m x)) =
      app f.iso.homIso.hom (transferMk f.context S.context x (S.flip m) y) :=
  (congrArg (toConj T.context).symm (f.app_swap y m x)).trans
      ((toConj T.context).symm_apply_apply _)

/-- The target's twist of the elbow, on names of triples. -/
@[reducible]
noncomputable def genMapEvTwist :
    letI := f.genEv; GenMap T.evTwistIso.hom :=
  letI := f.genEv
  { map := fun t => ((t.2.2, S.flip t.2.1, t.1), PUnit.unit)
    app_gen := fun t => (T.app_evTwistIso _).trans
      (congrArg (fun m => cmk (braiding B B) (evMor T.context) (evElt T.context m) _)
        (f.flip_homIso t.1 t.2.1 t.2.2)) }

/-- The squares carry the twist of the elbow to the twist of the elbow. -/
lemma evTwist_natural :
    f.pairHom ◁ T.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat f.context.hom f.context.hom) f.evSquare).hom =
      f.evSquare.hom ≫ S.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k) := by
  let := f.genEv; let := f.genHom
  have := f.isGenerating_genEv; have := f.isGenerating_genHom
  let := f.genMapEvIso; let := f.genMapEvTwist
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨y, m, x⟩, p, q⟩ := t
  refine (GenMap.app_gen (φ := (whiskerLeftIso f.pairHom T.evTwistIso ≪≫
    BicatSquare.paste (braidingNat f.context.hom f.context.hom) f.evSquare).hom) _).trans
    (Eq.trans (congrArg Gen.gen ?_) (GenMap.app_gen
      (φ := (f.evSquare ≪≫ whiskerRightIso S.evTwistIso (𝟙 (unit : Alg2 k))).hom) _).symm)
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact ((S.flip_evAct _ m).trans
    (congrArg (fun z => evAct S.context z (S.flip m)) (Algebra.TensorProduct.comm_tmul k _ _))).symm


/-- The isomorphism with the conjugate of the target exchanges the outer elements of a triple of
the inverse. -/
lemma flipInv_invIso (p : space f.context.hom) (n : space S.context.inv)
    (q : space f.context.hom) :
    T.flipInv (app f.iso.invIso.hom (transferMkInv f.context S.context p n q)) =
      app f.iso.invIso.hom (transferMkInv f.context S.context q (S.flipInv n) p) := by
  have h := congrArg
    (fun γ => app γ.invIso.hom (transferMkInv f.context S.context p n q)) f.swap_comp
  rw [app_trans_invIso, app_trans_invIso, StellarStructure.app_transferSwap_invIso] at h
  refine ((congrArg (toConjInv T.context).symm h).trans ?_)
  have h' : ∀ z, app (conjIso f.iso).invIso.hom (toConjInv _ z) =
      toConjInv T.context (app f.iso.invIso.hom z) := fun z => by
    simp [conjIso, equivalenceIsoOfPairing, isoMk, appEquiv]
  rw [h', LinearEquiv.symm_apply_apply]
  rfl

/-- The target's twist of the turned elbow, on names of triples. -/
@[reducible]
noncomputable def genMapCoevTwist :
    letI := f.genCoev; GenMap T.coevTwistIso.hom :=
  letI := f.genCoev
  { map := fun t => (PUnit.unit, (t.2.2, S.flipInv t.2.1, t.1))
    app_gen := fun t => (T.app_coevTwistIso _).trans
      (congrArg (fun n => cmk (coevMor T.context) (braiding B B) _ (coevElt T.context n))
        (f.flipInv_invIso t.1 t.2.1 t.2.2)) }

/-- The squares carry the twist of the turned elbow to the twist of the turned elbow. -/
lemma coevTwist_natural :
    𝟙 (unit : Alg2 k) ◁ T.coevTwistIso.hom ≫
        (BicatSquare.paste f.coevSquare (braidingNat f.context.hom f.context.hom)).hom =
      f.coevSquare.hom ≫ S.coevTwistIso.hom ▷ f.pairHom := by
  let := f.genCoev; let := f.genHom
  have := f.isGenerating_genCoev
  let := f.genIsoCoevIso; let := f.genMapCoevTwist
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨p, n, q⟩, ⟨⟩⟩ := t
  refine (GenMap.app_gen (φ := (whiskerLeftIso (𝟙 (unit : Alg2 k)) T.coevTwistIso ≪≫
    BicatSquare.paste f.coevSquare (braidingNat f.context.hom f.context.hom)).hom) _).trans
    (Eq.trans (congrArg Gen.gen ?_) (GenMap.app_gen
      (φ := (f.coevSquare ≪≫ whiskerRightIso S.coevTwistIso f.pairHom).hom) _).symm)
  refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)


/-- The identity square moves a scalar of the target past an element. -/
lemma app_idSquare_eq {g : A ⟶ B} {b : B} {p q : space g} (a : A)
    (h : lact g b p = ract g q a) :
    app (BicatSquare.id g).hom (cmk g (𝟙 B) b p) = cmk (𝟙 A) g q a := by
  refine (congrArg (app (λ_ g).inv) ((app_rightUnitor_hom_cmk g b p).trans
    (h.trans (app_leftUnitor_hom_cmk g q a).symm))).trans ?_
  exact app_inv_app_hom (λ_ g) _

/-- The square of a morphism at a zigzag. -/
noncomputable abbrev zigzagSquare :
    BicatSquare (zigzagFst (evMor S.context) (coevMor S.context))
      (zigzagFst (evMor T.context) (coevMor T.context)) f.context.hom f.context.hom :=
  BicatSquare.paste (rightUnitorNat f.context.hom)
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f.context.hom) f.coevSquare)
      (BicatSquare.paste (associatorNat f.context.hom f.context.hom f.context.hom).mate
        (BicatSquare.paste (BicatSquare.tensor f.evSquare (BicatSquare.id f.context.hom))
          (leftUnitorNat f.context.hom))))

set_option synthInstance.maxSize 4000 in
-- The pasting has a long description on names.
/-- The squares carry the death of a zigzag to the death of a zigzag. -/
lemma cusp_natural :
    f.context.hom ◁ T.cuspIso.hom ≫ (BicatSquare.id f.context.hom).hom =
      f.zigzagSquare.hom ≫ S.cuspIso.hom ▷ f.context.hom := by
  let := f.genEv; let := f.genCoev; let := f.genHom
  have := f.isGenerating_genEv; have := f.isGenerating_genCoev; have := f.isGenerating_genHom
  let := f.genMapEvIso; let := f.genIsoCoevIso
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟩, ⟨y, m, x⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩, p₁, n, q₁⟩, ⟨⟩⟩, p⟩ := t
  rw [app_comp, app_comp, GenMap.app_gen (φ := f.zigzagSquare.hom)]
  refine (congrArg (app (BicatSquare.id f.context.hom).hom)
    ((app_whiskerLeft_cmk _ _ _ _ _).trans (congrArg (fun z => cmk f.context.hom (𝟙 B) z p)
      (T.app_cuspIso_hom_cuspElt _ _)))).trans (Eq.trans ?_
      ((app_whiskerRight_cmk _ _ _ _ _).trans (congrArg (cmk (𝟙 A) f.context.hom _)
        (S.app_cuspIso_hom_cuspElt _ _))).symm)
  show app (BicatSquare.id f.context.hom).hom (cmk f.context.hom (𝟙 B)
      (unitPairing T.context
        (T.flipInv (app f.iso.invIso.hom (transferMkInv f.context S.context p₁ n q₁)))
        (app f.iso.homIso.hom (transferMk f.context S.context y m x))) p) =
    cmk (𝟙 A) f.context.hom q₁ (unitPairing S.context (S.flipInv n)
      (evAct S.context (unitPairing f.context x p ⊗ₜ unitPairing f.context y p₁) m))
  refine app_idSquare_eq _ ?_
  rw [flipInv_invIso, unitPairing_equivalenceIso, unitPairing_transferContext, pairing_assoc,
    ← ract_mul, evAct_tmul, ← unitPairing_balance, unitPairing_ract]


/-- A saddle factor of the target, acting on the morphism. -/
lemma lact_saddleFactor (y x : space f.context.inv) (m : space S.context.hom)
    (p₁ q₁ p : space f.context.hom) (n : space S.context.inv) (c : B) :
    lact f.context.hom (saddleFactor T.context
        (app f.iso.invIso.hom (transferMkInv f.context S.context p₁ n q₁))
        (app f.iso.homIso.hom (transferMk f.context S.context y m x)) c) p =
      ract f.context.hom p₁ (unitPairing S.context
        (ract S.context.inv n (opLin A (unitPairing f.context y (lact f.context.hom c q₁)))) m *
          unitPairing f.context x p) := by
  rw [saddleFactor_apply, ← app_lact, lact_transferMk, LinearEquiv.symm_apply_apply,
    unitPairing_equivalenceIso, unitPairing_transferContext, pairing_assoc, ← ract_mul,
    ← unitPairing_balance, unitPairing_balance]

/-- A saddle factor of the source, on an element evaluated by the morphism. -/
lemma saddleFactor_evAct (n : space S.context.inv) (m : space S.context.hom) (u v a : A) :
    saddleFactor S.context n (evAct S.context (u ⊗ₜ v) m) a =
      unitPairing S.context (ract S.context.inv n (opLin A (v * a))) m * u := by
  rw [saddleFactor_apply, evAct_tmul, ← lact_mul, ← opLin_mul, ← unitPairing_balance,
    unitPairing_ract]

/-- The saddle of the target at a transferred tensor, acting on two elements of the morphism. -/
lemma lact_saddle_transferTensorMap {e : A ⊗[k] A} (he : IsBicentralTensor k e)
    (z z' : space (f.context.inv ≫ f.context.hom)) (y x : space f.context.inv)
    (m : space S.context.hom) (p₁ q₁ p q : space f.context.hom) (n : space S.context.inv) :
    lact f.pairHom (TensorProduct.map (saddleFactor T.context
        (app f.iso.invIso.hom (transferMkInv f.context S.context p₁ n q₁))
        (app f.iso.homIso.hom (transferMk f.context S.context y m x))) LinearMap.id
          (transferTensorMap f.context he z z')) (f.pairElt p q) =
      ract f.pairHom (f.pairElt p₁ (lact f.context.hom (counitMap f.context z') q₁))
        (saddleForm S.context e n (evAct S.context (unitPairing f.context x p ⊗ₜ
          unitPairing f.context y (lact f.context.hom (counitMap f.context z) q)) m)) := by
  induction z using cmk_induction with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    exact LinearMap.map_zero₂ (lact f.pairHom) _
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
    refine (LinearMap.map_add₂ (lact f.pairHom) _ _ _).trans ?_
    rw [h₁, h₂]
    exact (map_add (ract f.pairHom _) _ _).symm
  | tmul mi ni =>
    induction z' using cmk_induction with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply]
      exact (LinearMap.map_zero₂ (lact f.pairHom) _).trans
        (LinearMap.map_zero₂ (ract f.pairHom) _).symm
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply]
      refine (LinearMap.map_add₂ (lact f.pairHom) _ _ _).trans ?_
      rw [h₁, h₂]
      exact (LinearMap.map_add₂ (ract f.pairHom) _ _ _).symm
    | tmul mj nj =>
      rw [transferTensorMap_cmk, counitMap_cmk, counitMap_cmk, pairing_assoc, pairing_assoc,
        unitPairing_ract]
      set zi := unitPairing f.context ni q
      set zj := unitPairing f.context nj q₁
      let Φ : A →ₗ[k] space f.context.hom :=
        (ract f.context.hom p₁).comp ((LinearMap.mulRight k (unitPairing f.context x p)).comp
          (((unitPairing S.context).flip m).comp ((ract S.context.inv n).comp
            ((opLin A).toLinearMap.comp (LinearMap.mulLeft k (unitPairing f.context y mi))))))
      let Ψ : A ⊗[k] A →ₗ[k] space f.pairHom :=
        TensorProduct.lift (f.pairElt.compl₁₂ Φ (ract f.context.hom mj))
      have h₁ : ∀ w : A ⊗[k] A, lact f.pairHom (TensorProduct.map (saddleFactor T.context
          (app f.iso.invIso.hom (transferMkInv f.context S.context p₁ n q₁))
          (app f.iso.homIso.hom (transferMk f.context S.context y m x))) LinearMap.id
            (TensorProduct.map (twistedPairing f.context mi nj) (twistedPairing f.context mj ni) w))
            (f.pairElt p q) = Ψ (w * (zj ⊗ₜ zi)) := fun w => by
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero, zero_mul]
          exact LinearMap.map_zero₂ (lact f.pairHom) _
        | add w w' hw hw' =>
          simp only [map_add, add_mul]
          exact (LinearMap.map_add₂ (lact f.pairHom) _ _ _).trans (congrArg₂ (· + ·) hw hw')
        | tmul a b =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            ← pairElt_lact, lact_saddleFactor, twistedPairing_apply, twistedPairing_apply,
            pairing_assoc, pairing_assoc, ← ract_mul, ← ract_mul, unitPairing_ract,
            Algebra.TensorProduct.tmul_mul_tmul]
          rfl
      have h₂ : ∀ w : A ⊗[k] A, ract f.pairHom (f.pairElt p₁ (ract f.context.hom mj zj))
          (TensorProduct.map (saddleFactor S.context n
              (evAct S.context (unitPairing f.context x p ⊗ₜ
            (unitPairing f.context y mi * zi)) m)) LinearMap.id w) = Ψ ((zi ⊗ₜ zj) * w) :=
        fun w => by
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero, mul_zero]
          exact map_zero (ract f.pairHom _)
        | add w w' hw hw' =>
          simp only [map_add, mul_add]
          exact (map_add (ract f.pairHom _) _ _).trans (congrArg₂ (· + ·) hw hw')
        | tmul a b =>
          rw [TensorProduct.map_tmul, LinearMap.id_apply, ← pairElt_ract, saddleFactor_evAct,
            ← ract_mul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
          rfl
      refine (h₁ e).trans (Eq.trans ?_ (h₂ e).symm)
      refine congrArg Ψ ?_
      have ha := he zi 1
      have hb := he 1 zj
      rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at ha hb
      calc e * (zj ⊗ₜ zi) = e * (zj ⊗ₜ 1) * (1 ⊗ₜ zi) := by
            rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = (1 ⊗ₜ zj) * (e * (1 ⊗ₜ zi)) := by rw [hb, mul_assoc]
        _ = (zi ⊗ₜ zj) * e := by
            rw [← ha, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]


/-- The squares carry a separating saddle to a separating saddle. -/
lemma saddle_natural {e : A ⊗[k] A} (he : IsBicentralTensor k e) {e' : B ⊗[k] B}
    (he' : IsBicentralTensor k e') (h : transferTensor f.context he = e') :
    f.pairHom ◁ saddleHom T.context he' ≫ (BicatSquare.id f.pairHom).hom =
      (BicatSquare.paste f.evSquare f.coevSquare).hom ≫ saddleHom S.context he ▷ f.pairHom := by
  subst h
  let := f.genEv; let := f.genCoev; let := f.genHom
  have := f.isGenerating_genEv; have := f.isGenerating_genCoev; have := f.isGenerating_genHom
  let := f.genMapEvIso; let := f.genIsoCoevIso
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨⟨p₁, n, q₁⟩, y, m, x⟩, p, q⟩ := t
  rw [app_comp, app_comp, GenMap.app_gen (φ := (BicatSquare.paste f.evSquare f.coevSquare).hom)]
  refine (congrArg (app (BicatSquare.id f.pairHom).hom)
    ((app_whiskerLeft_cmk _ _ _ _ _).trans (congrArg (fun z => cmk f.pairHom (𝟙 (tensorObj B B)) z
      (f.pairElt p q)) (saddleMap_cmk T.context _ _ _)))).trans (Eq.trans ?_
      ((app_whiskerRight_cmk _ _ _ _ _).trans (congrArg (cmk (𝟙 (tensorObj A A)) f.pairHom _)
        (saddleMap_cmk S.context _ _ _))).symm)
  refine app_idSquare_eq _ ?_
  exact (f.lact_saddle_transferTensorMap he (counitRepr f.context) (counitRepr f.context) y x m
    p₁ q₁ p q n).trans (by rw [counitMap_counitRepr, lact_one, lact_one]; rfl)

end Canon.StellarHom
