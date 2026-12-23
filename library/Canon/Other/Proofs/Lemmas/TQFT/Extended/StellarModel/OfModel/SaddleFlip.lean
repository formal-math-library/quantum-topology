import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Flip

/-!
# The cusp flip determines a saddle

Reading the fold on three strands as the tensor product of the algebra with the elbow, and pairing
the elbow with an element of the other, recovers a saddle from one side of the cusp flip.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- A linear function of a cell born on the right and a further cell may be evaluated on the
generators of the composite from which the born element comes. -/
lemma map_app_rightUnitor_inv_comp_eq {f h i : A ⟶ B} {g : B ⟶ B}
    [BicategoricalCoherence (f ≫ g) h] {C D E : Alg2 k} {p : C ⟶ D} {p' : D ⟶ E}
    {η : 𝟙 B ⟶ g} {θ : h ⟶ i} {x : space f} {X : Type u} [AddCommGroup X] [Module k X]
    (Ξ : space i →ₗ[k] X) (L : space (p ≫ p') →ₗ[k] space g) (G : space (p ≫ p') →ₗ[k] X)
    (q : space (p ≫ p')) (hη : app η (1 : B) = L q)
    (hθ : ∀ y z, Ξ (app θ (app (BicategoricalCoherence.iso (f := f ≫ g) (g := h)).hom
      (cmk f g (L (cmk p p' y z)) x))) = G (cmk p p' y z)) :
    Ξ (app ((ρ_ f).inv ≫ f ◁ η ⊗≫ θ) x) = G q := by
  rw [app_rightUnitor_inv_comp, hη]
  exact LinearMap.congr_fun
    (f := Ξ.comp ((app θ).comp ((app (BicategoricalCoherence.iso (f := f ≫ g) (g := h)).hom).comp
      (((cmk f g).flip x).comp L)))) (cmk_ext _ _ hθ) q

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2 Bord2 Bord2.ElbowCells
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- The left action of the strand on the elbow beside it. -/
noncomputable def strandAct :
    A →ₗ[k] (A ⊗[k] space S.context.hom) →ₗ[k] A ⊗[k] space S.context.hom :=
  ((TensorProduct.mapBilinear (RingHom.id k) A (space S.context.hom) A (space S.context.hom)).flip
    LinearMap.id).comp (LinearMap.mul k A)

lemma strandAct_tmul (c x : A) (m : space S.context.hom) :
    S.strandAct c (x ⊗ₜ[k] m) = (c * x) ⊗ₜ[k] m := rfl

/-- An element of a strand beside an elbow, in a tensor product of modules. -/
noncomputable def strandElbow :
    space (tensorHom (𝟙 A) (evMor S.context)) →ₗ[k] A ⊗[k] space S.context.hom :=
  TensorProduct.lift (M := A) (N := space (evMor S.context))
    ((TensorProduct.mk k A (space S.context.hom)).compl₂ (evElt S.context).symm.toLinearMap)

lemma strandElbow_tmk (x : A) (m : space S.context.hom) :
    S.strandElbow (tmk (𝟙 A) (evMor S.context) x (evElt S.context m)) = x ⊗ₜ[k] m := rfl

set_option backward.isDefEq.respectTransparency false in
lemma strandElbow_lact (p : A ⊗[k] k) (z : space (tensorHom (𝟙 A) (evMor S.context))) :
    S.strandElbow (lact _ p z) =
      S.strandAct ((rightUnitEquiv A).symm p) (S.strandElbow z) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul a c =>
    induction z using tmk_induction with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x m =>
      obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
      show S.strandElbow (tmk _ _ (lact (𝟙 A) a x) (lact (evMor S.context) c (evElt S.context m)))
        = S.strandAct (c • a) (x ⊗ₜ[k] m)
      rw [lact_id, lact_evElt, strandElbow_tmk, strandAct_tmul, TensorProduct.tmul_smul,
        smul_mul_assoc]
      rfl

/-- The fold on the right, in a tensor product of modules. -/
noncomputable def foldRightRead :
    space (foldRight (a := A) (b := A) (evMor S.context)) →ₗ[k] A ⊗[k] space S.context.hom :=
  descPre (h := (assocEquiv A A A).toAlgHom)
    (g := tensorHom (𝟙 A) (evMor S.context) ≫ (rightUnitor A).inv)
    (descPost (f := tensorHom (𝟙 A) (evMor S.context)) (h := (rightUnitEquiv A).symm.toAlgHom)
      S.strandAct
      (fun c c' x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x m => rw [strandAct_tmul, strandAct_tmul, strandAct_tmul, mul_assoc])
      S.strandElbow S.strandElbow_lact)

set_option backward.isDefEq.respectTransparency false in
lemma foldRightRead_lact (x : A) (m : space S.context.hom) :
    S.foldRightRead (lact _ x (S.foldRightElt m)) = x ⊗ₜ[k] m := by
  refine (congrArg S.foldRightRead (lact_cmk _ _ _ _ _)).trans ?_
  refine (descPre_cmk _ _ _).trans ?_
  refine (congrArg _ (ract_one _ _)).trans ?_
  refine (congrArg _ (lact_cmk _ _ _ _ _)).trans ?_
  refine (descPost_cmk _ _ _ _ _ _).trans ?_
  refine (S.strandAct_tmul _ 1 m).trans (congrArg (· ⊗ₜ[k] m) ?_)
  exact (mul_one _).trans (mul_one x)

/-- Pairing the elbow of a fold on the right with an element of the other elbow. -/
noncomputable def foldRightPair (n₀ : space S.context.inv) :
    space (foldRight (a := A) (b := A) (evMor S.context)) →ₗ[k] A ⊗[k] A :=
  (TensorProduct.map LinearMap.id
    ((opLin A).symm.toLinearMap.comp (((counitPairing S.context).flip n₀).comp S.flip))).comp
      S.foldRightRead

set_option backward.isDefEq.respectTransparency false in
lemma foldRightPair_ract (n₀ : space S.context.inv) (m : space S.context.hom) (p : A ⊗[k] A) :
    S.foldRightPair n₀ (ract _ (S.foldRightElt (S.flip m)) (p ⊗ₜ[k] (1 : A))) =
      ((1 : A) ⊗ₜ[k] (opLin A).symm (counitPairing S.context m n₀)) * p := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, mul_add, hp, hq]
  | tmul x y =>
    rw [ract_foldRightElt, evAct_tmul]
    refine (congrArg (TensorProduct.map LinearMap.id
      ((opLin A).symm.toLinearMap.comp (((counitPairing S.context).flip n₀).comp S.flip)))
      (S.foldRightRead_lact _ _)).trans ?_
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.id_apply]
    refine congrArg (x ⊗ₜ[k] ·) ?_
    show (opLin A).symm (counitPairing S.context
        (S.flip (lact S.context.hom (opLin A (1 : A)) (ract S.context.hom (S.flip m) y))) n₀) = _
    rw [flip_lact, ract_one, flip_ract, flip_flip, counitPairing_lact, opLin_symm_mul,
      LinearEquiv.symm_apply_apply]

variable (d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
  (coevMor S.context))

set_option backward.isDefEq.respectTransparency false in
/-- Any saddle separates two elbows beside a strand. -/
lemma app_anySaddle_beside (σ : evMor S.context ≫ coevMor S.context ⟶ 𝟙 (tensorObj A A))
    (n : space S.context.inv) (m : space S.context.hom) :
    app ((compTensorRight (evMor S.context) (coevMor S.context) A).hom ≫
        tensorHom₂ σ (𝟙 (𝟙 A)) ≫ (tensorId (tensorObj A A) A).hom)
      (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        ((n, ⟨⟩), (m, ⟨⟩))) =
      ((app σ (cmk (evMor S.context) (coevMor S.context) (coevElt S.context n)
          (evElt S.context m)) : A ⊗[k] A) ⊗ₜ[k] (1 : A) : (A ⊗[k] A) ⊗[k] A) := by
  refine (app_comp _ _ _).trans ((congrArg _ (S.compTensorRight_elbows n m)).trans ?_)
  refine (app_comp _ _ _).trans ((congrArg _ (app_tensorMap_tmk σ (𝟙 (𝟙 A)) _ _)).trans ?_)
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
-- Both sides are long pastings.
/-- The first side of the cusp flip, paired with an element, is the saddle. -/
lemma foldRightPair_flipCuspSaddle (hc : d.cuspFst'.inv = S.cuspReflIso.inv)
    (n₀ : space S.context.inv) (m : space S.context.hom) :
    S.foldRightPair n₀ (app d.flipCuspSaddle (S.foldLeftElt m)) =
      app d.saddle.hom (cmk (evMor S.context) (coevMor S.context) (coevElt S.context n₀)
        (evElt S.context m)) := by
  refine Eq.trans (map_app_rightUnitor_inv_comp_eq (p := S.context.hom) (p' := S.context.inv)
    (S.foldRightPair n₀) ((app S.reflectIso.inv).comp S.cuspInvMap)
    ((app d.saddle.hom).comp
      (((cmk (evMor S.context) (coevMor S.context)).flip (evElt S.context m)).comp
        ((coevElt S.context).toLinearMap.comp
          (((lact S.context.inv).flip n₀).comp (app S.context.unit.inv)))))
    (app S.context.unit.hom (1 : A)) ?_ ?_) ?_
  · rw [hc]; exact S.app_cuspReflIso_inv 1
  · intro n m'
    rw [LinearMap.comp_apply, app_reflectIso_inv_cuspInvMap]
    refine (congrArg (S.foldRightPair n₀) ((app_bicategoricalComp _ _ _).trans
      ((app_bicategoricalComp _ _ _).trans ?_))).trans (Eq.trans
        (S.foldRightPair_ract n₀ m' (app d.saddle.hom (cmk (evMor S.context) (coevMor S.context)
          (coevElt S.context n) (evElt S.context m)))) ?_)
    · refine (congrArg (fun w => app _ (app _ (app _ (app _ (app _ w)))))
        (S.flip_coherence₁ (S.flip m') n m)).trans ?_
      refine (congrArg (fun w => app _ (app _ (app _ (app _ w))))
        (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
      refine (congrArg (fun w => app _ (app _ (app _ w)))
        (S.flip_coherence₂ (S.flip m') n m)).trans ?_
      refine (congrArg (fun w => app _ (app _ w)) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
      refine (congrArg (fun w => app _ (app _ (cmk _ _ _ w)))
        (S.app_anySaddle_beside d.saddle.hom n m)).trans ?_
      exact (app_id _).trans (S.flip_coherence₃ (S.flip m') _)
    · refine ((lact_id (A := tensorAlg A A) _ _).symm.trans
        (app_lact d.saddle.hom _ _).symm).trans ?_
      refine congrArg (app d.saddle.hom) ((lact_cmk _ _ _ _ _).trans ?_)
      refine congrArg (fun w => cmk (evMor S.context) (coevMor S.context) w (evElt S.context m))
        ((lact_coevElt S.context _ _ n).trans (congrArg (coevElt S.context) ?_))
      rw [LinearEquiv.apply_symm_apply, ← pairing_assoc']
      exact lact_one S.context.inv _
  · refine congrArg (fun w => app d.saddle.hom (cmk (evMor S.context) (coevMor S.context)
      (coevElt S.context w) (evElt S.context m))) ?_
    exact (congrArg (fun a => lact S.context.inv a n₀)
      (app_inv_app_hom S.context.unit (1 : A))).trans (lact_one S.context.inv n₀)

/-- Two saddles with equal first sides of the cusp flip are equal. -/
theorem saddle_eq_of_flipCuspSaddle_eq
    (d' : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
      (coevMor S.context))
    (hc : d.cuspFst'.inv = S.cuspReflIso.inv) (hc' : d'.cuspFst'.inv = S.cuspReflIso.inv)
    (h : d.flipCuspSaddle = d'.flipCuspSaddle) : d.saddle.hom = d'.saddle.hom := by
  refine hom₂_ext fun x => ?_
  induction x using cmk_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
    obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
    exact (S.foldRightPair_flipCuspSaddle d hc n m).symm.trans
      ((congrArg (fun φ => S.foldRightPair n (app φ (S.foldLeftElt m))) h).trans
        (S.foldRightPair_flipCuspSaddle d' hc' n m))

end Canon.StellarStructure
