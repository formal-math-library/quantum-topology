import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Flip
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Frobenius

/-!
# The reversed cusp flip of a stellar algebra

Both sides of the reversed cusp flip send the fold on the right with an element `m` of the context
to the copairing spread over the fold on the left with the flipped element; the symmetry of the
copairing identifies the two.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory

/-- A cell born on the left of a 1-morphism, whose value at the unit comes linearly from an element
of a composite, may be evaluated on the generators of that composite. -/
lemma app_leftUnitor_inv_comp_eq {k : Type u} [CommRing k] {A B C D E : Alg2 k} {f h i : A ⟶ B}
    {g : A ⟶ A} [BicategoricalCoherence (g ≫ f) h] {p : C ⟶ D} {p' : D ⟶ E} {η : 𝟙 A ⟶ g}
    {θ : h ⟶ i} {x : space f} {L : space (p ≫ p') →ₗ[k] space g}
    {G : space (p ≫ p') →ₗ[k] space i} (q : space (p ≫ p')) (hη : app η (1 : A) = L q)
    (hθ : ∀ y z, app θ (app (BicategoricalCoherence.iso (f := g ≫ f) (g := h)).hom
      (cmk g f x (L (cmk p p' y z)))) = G (cmk p p' y z)) :
    app ((λ_ f).inv ≫ η ▷ f ⊗≫ θ) x = G q := by
  rw [app_leftUnitor_inv_comp, hη]
  exact LinearMap.congr_fun
    (f := (app θ).comp ((app (BicategoricalCoherence.iso (f := g ≫ f) (g := h)).hom).comp
      ((cmk g f x).comp L))) (cmk_ext _ _ hθ) q

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2 Bord2 Bord2.ElbowCells
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- The fold on the left, as a linear map. -/
noncomputable def foldLeftMap :
    space S.context.hom →ₗ[k] space (foldLeft (evMor S.context)) :=
  (cmk (tensorHom (evMor S.context) (𝟙 A)) (leftUnitor A).hom (pt _)).comp
    (((tmk (evMor S.context) (𝟙 A)).flip (pt (𝟙 A))).comp (evElt S.context).toLinearMap)

/-- Elements of the algebra acting on the fold on the left. -/
noncomputable def foldLeftAct :
    A →ₗ[k] space S.context.hom →ₗ[k] space (foldLeft (evMor S.context)) :=
  (lact (foldLeft (evMor S.context))).compl₂ S.foldLeftMap

set_option backward.isDefEq.respectTransparency false in
/-- A product in three strands moves across the fold on the left. -/
lemma ract_foldLeftElt (x y z : A) (m : space S.context.hom) :
    ract (foldLeft (evMor S.context)) (S.foldLeftElt m) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      lact _ z (S.foldLeftElt (evAct S.context (x ⊗ₜ[k] y) m)) := by
  refine (ract_cmk _ _ _ _ _).trans (Eq.trans ?_ (lact_cmk _ _ _ _ _).symm)
  have h : ract (tensorBimodule (evMor S.context) (𝟙 A))
      (tmk (evMor S.context) (𝟙 A) (evElt S.context m) (pt (𝟙 A))) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      lact (tensorBimodule (evMor S.context) (𝟙 A)) ((1 : k) ⊗ₜ[k] z)
        (tmk (evMor S.context) (𝟙 A) (evElt S.context (evAct S.context (x ⊗ₜ[k] y) m))
          (pt (𝟙 A))) := by
    refine (ract_tmk (evMor S.context) (𝟙 A) _ _ _ _).trans
      (Eq.trans ?_ (lact_tmk (evMor S.context) (𝟙 A) _ _ _ _).symm)
    refine congrArg₂ (fun u v => tmk (evMor S.context) (𝟙 A) u v)
      (lact_one (evMor S.context) _).symm ?_
    exact (ract_id (1 : A) z).trans ((one_mul z).trans ((mul_one z).symm.trans
      (lact_id z (1 : A)).symm))
  refine (congrArg (cmk (tensorHom (evMor S.context) (𝟙 A)) (leftUnitor A).hom _) h).trans ?_
  refine (cmk_ract _ _ _ _ _).symm.trans ?_
  refine congrArg (fun w => cmk _ _ w _) ?_
  refine (ract_pt _ _).trans (congrArg (fun c => lact _ c (pt _)) ?_)
  exact one_smul k z

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- A zigzag born beside the fold on the right is read as two elbows beside a strand. -/
lemma flip_coherence₆ (m m' : space S.context.hom) (n : space S.context.inv) :
    app (BicategoricalCoherence.iso
        (f := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
          𝟙 (tensorObj A unit) ≫ tensorHom (𝟙 A) (coevMor S.context) ≫
            (associator A A A).inv ≫ foldLeft (evMor S.context))
        (g := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
          tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
            foldLeft (evMor S.context))).hom
      (app (((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ◁
          (rightUnitor A).counit.hom ▷ (tensorHom (𝟙 A) (coevMor S.context) ≫
            (associator A A A).inv ≫ foldLeft (evMor S.context)))
        (app (BicategoricalCoherence.iso
            (f := foldRight (a := A) (b := A) (evMor S.context) ≫
              zigzagFst (evMor S.context) (coevMor S.context))
            (g := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
              ((rightUnitor A).inv ≫ (rightUnitor A).hom) ≫
                tensorHom (𝟙 A) (coevMor S.context) ≫ (associator A A A).inv ≫
                  foldLeft (evMor S.context))).hom
          (cmk _ _ (S.cuspElt m' n) (S.foldRightElt m)))) =
      Gen.gen (M := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
          tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
            foldLeft (evMor S.context))
        ((((⟨⟩, (m', ⟨⟩)), ⟨⟩), ((⟨⟩, n), (⟨⟩, m))), ⟨⟩) :=
  GenIso.app_gen (e := BicategoricalCoherence.iso
      (f := foldRight (a := A) (b := A) (evMor S.context) ≫
        zigzagFst (evMor S.context) (coevMor S.context))
      (g := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
        ((rightUnitor A).inv ≫ (rightUnitor A).hom) ≫
          tensorHom (𝟙 A) (coevMor S.context) ≫ (associator A A A).inv ≫
            foldLeft (evMor S.context)) ≪≫
    whiskerLeftIso ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context))
      (whiskerRightIso (rightUnitor A).counit (tensorHom (𝟙 A) (coevMor S.context) ≫
        (associator A A A).inv ≫ foldLeft (evMor S.context))) ≪≫
    BicategoricalCoherence.iso
      (f := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
        𝟙 (tensorObj A unit) ≫ tensorHom (𝟙 A) (coevMor S.context) ≫
          (associator A A A).inv ≫ foldLeft (evMor S.context))
      (g := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
        tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
          foldLeft (evMor S.context)))
    (((((⟨⟩, (m', ⟨⟩)), ⟨⟩), (⟨⟩, n)), ⟨⟩), ((⟨⟩, (⟨⟩, m)), ⟨⟩))

/-- Two elbows on the last two of three strands, brought together. -/
lemma compTensorLeft_elbows (n : space S.context.inv) (m : space S.context.hom) :
    app (compTensorLeft A (evMor S.context) (coevMor S.context)).hom
      (Gen.gen (M := tensorHom (𝟙 A) (evMor S.context) ≫ tensorHom (𝟙 A) (coevMor S.context))
        ((⟨⟩, n), (⟨⟩, m))) =
      tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) (pt (𝟙 A))
        (cmk (evMor S.context) (coevMor S.context) (coevElt S.context n) (evElt S.context m)) :=
  GenIso.app_gen (e := compTensorLeft A (evMor S.context) (coevMor S.context))
    ((⟨⟩, n), (⟨⟩, m))

set_option backward.isDefEq.respectTransparency false in
/-- A saddle separates two elbows on the last two of three strands. -/
lemma app_saddle_beside_left {e : A ⊗[k] A} {he : IsBicentralTensor k e}
    {σ : evMor S.context ≫ coevMor S.context ⟶ 𝟙 (tensorObj A A)}
    (hs : σ = saddleHom S.context he) (n : space S.context.inv) (m : space S.context.hom) :
    app ((compTensorLeft A (evMor S.context) (coevMor S.context)).hom ≫
        tensorHom₂ (𝟙 (𝟙 A)) σ ≫ (tensorId A (tensorObj A A)).hom)
      (Gen.gen (M := tensorHom (𝟙 A) (evMor S.context) ≫ tensorHom (𝟙 A) (coevMor S.context))
        ((⟨⟩, n), (⟨⟩, m))) =
      ((1 : A) ⊗ₜ[k] (TensorProduct.map (saddleFactor S.context n m) LinearMap.id e) :
        A ⊗[k] (A ⊗[k] A)) := by
  refine (app_comp _ _ _).trans ((congrArg _ (S.compTensorLeft_elbows n m)).trans ?_)
  refine (app_comp _ _ _).trans ((congrArg _ (app_tensorMap_tmk (𝟙 (𝟙 A)) σ _ _)).trans ?_)
  subst hs
  show _ = ((1 : A) ⊗ₜ[k] (TensorProduct.map (saddleFactor S.context n m) LinearMap.id e))
  rw [← saddleMap_cmk]
  rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- An element left between the two associators acts on the fold on the left. -/
lemma flip_coherence₇ (m : space S.context.hom) (p : A ⊗[k] (A ⊗[k] A)) :
    app (BicategoricalCoherence.iso
        (f := 𝟙 (tensorObj (tensorObj A A) A) ≫ foldLeft (evMor S.context))
        (g := foldLeft (evMor S.context))).hom
      (app ((associator A A A).unit.inv ▷ foldLeft (evMor S.context))
        (app (BicategoricalCoherence.iso
            (f := (associator A A A).hom ≫ 𝟙 (tensorObj A (tensorObj A A)) ≫
              (associator A A A).inv ≫ foldLeft (evMor S.context))
            (g := ((associator A A A).hom ≫ (associator A A A).inv) ≫
              foldLeft (evMor S.context))).hom
          (cmk (associator A A A).hom _ (cmk (𝟙 (tensorObj A (tensorObj A A)))
              ((associator A A A).inv ≫ foldLeft (evMor S.context))
              (cmk (associator A A A).inv _ (S.foldLeftElt m) (pt _))
              (p : (tensorObj A (tensorObj A A) : Alg2 k)))
            (pt _)))) =
      ract (foldLeft (evMor S.context)) (S.foldLeftElt m)
        ((assocEquiv A A A).symm p) := by
  let y := cmk (associator A A A).inv _ (S.foldLeftElt m) (pt _)
  let g := (associator A A A).inv ≫ foldLeft (evMor S.context)
  let q : (tensorObj A (tensorObj A A) : Alg2 k) := p
  have h1 : cmk (𝟙 (tensorObj A (tensorObj A A))) g y q =
      ract (𝟙 (tensorObj A (tensorObj A A)) ≫ g)
        (cmk (𝟙 (tensorObj A (tensorObj A A))) g y (1 : (tensorObj A (tensorObj A A) : Alg2 k)))
        q :=
    ((ract_cmk _ _ _ _ _).trans (congrArg (cmk _ g y)
      ((ract_id (A := tensorObj A (tensorObj A A)) _ q).trans (one_mul q)))).symm
  have h2 : lact (associator A A A).hom q (pt (associator A A A).hom) =
      ract (associator A A A).hom (pt (associator A A A).hom)
        ((assocEquiv A A A).symm p : (tensorObj (tensorObj A A) A : Alg2 k)) := by
    refine Eq.trans (congrArg (fun c => lact (associator A A A).hom c (pt _)) ?_) (ract_pt _ _).symm
    exact ((assocEquiv A A A).apply_symm_apply p).symm
  refine (congrArg (fun w => app _ (app _ (app _ (cmk (associator A A A).hom _ w (pt _)))))
      h1).trans ?_
  refine (congrArg (fun w => app _ (app _ (app _ w)))
    ((cmk_ract _ _ _ _ _).trans
        ((congrArg (cmk _ _ _) h2).trans (ract_cmk _ _ _ _ _).symm))).trans ?_
  refine (congrArg (fun w => app _ (app _ w)) (app_ract _ _ _)).trans ?_
  refine (congrArg (app _) (app_ract _ _ _)).trans ((app_ract _ _ _).trans ?_)
  exact congrArg (fun w => ract _ w ((assocEquiv A A A).symm p))
    (GenIso.app_gen (e := BicategoricalCoherence.iso
        (f := (associator A A A).hom ≫ 𝟙 (tensorObj A (tensorObj A A)) ≫
          (associator A A A).inv ≫ foldLeft (evMor S.context))
        (g := ((associator A A A).hom ≫ (associator A A A).inv) ≫
          foldLeft (evMor S.context)) ≪≫
      whiskerRightIso (associator A A A).unit.symm (foldLeft (evMor S.context)) ≪≫
      BicategoricalCoherence.iso
        (f := 𝟙 (tensorObj (tensorObj A A) A) ≫ foldLeft (evMor S.context))
        (g := foldLeft (evMor S.context)))
      ((((((⟨⟩, (m, ⟨⟩))), ⟨⟩), ⟨⟩)), ⟨⟩))

variable (d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
  (coevMor S.context))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first side of the reversed cusp flip on a fold. -/
lemma app_flipCuspSaddleRev (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    {T : Finset (A × A)} (hT : F.copairing = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2)
    (hs : d.saddle'.hom = saddleHom S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst.inv = S.cuspIso.inv) (m : space S.context.hom) :
    app d.flipCuspSaddleRev (S.foldRightElt m) =
      ∑ i ∈ T, S.foldLeftAct i.2 (ract S.context.hom (S.flip m) i.1) := by
  let G : space (S.context.hom ≫ S.context.inv) →ₗ[k] space (foldLeft (evMor S.context)) :=
    ∑ j ∈ T, (S.foldLeftAct j.2).comp ((ract S.context.hom (S.flip m)).comp
      ((LinearMap.mulLeft k j.1).comp (app S.context.unit.inv)))
  refine Eq.trans (app_rightUnitor_inv_comp_eq (p := S.context.hom) (p' := S.context.inv)
    (L := S.cuspInvMap) (G := G) (app S.context.unit.hom (1 : A)) ?_ ?_) ?_
  · rw [hc]; exact S.app_cuspIso_inv 1
  · intro n m'
    refine (app_bicategoricalComp _ _ _).trans ?_
    refine (app_bicategoricalComp _ _ _).trans ?_
    refine (app_bicategoricalComp _ _ _).trans ?_
    rw [cuspInvMap_cmk]
    refine (congrArg (fun w => app _ (app _ (app _ (app _ (app _ w)))))
      (S.flip_coherence₆ m m' (S.flipInv n))).trans ?_
    refine (congrArg (fun w => app _ (app _ (app _ (app _ w))))
      (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
    refine (congrArg (fun w => app _ (app _ (app _ (app _ (cmk _ _ w _)))))
      ((app_whiskerRight_cmk _ _ _ _ _).trans
        (congrArg (cmk _ _ _) (S.app_saddle_beside_left hs (S.flipInv n) m)))).trans ?_
    refine (app_id _).trans ?_
    refine (S.flip_coherence₇ m' _).trans ?_
    simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    rw [hT, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, saddleFactor_apply, LinearMap.id_apply]
    refine (S.ract_foldLeftElt 1 _ _ m').trans ?_
    refine congrArg (S.foldLeftAct i.2) ?_
    have hpair : opLin A (unitPairing S.context (S.flipInv n)
        (lact S.context.hom (opLin A i.1) m)) =
        counitPairing S.context (ract S.context.hom (S.flip m) i.1) n := by
      rw [S.counitPairing_eq, ← flip_lact, flip_flip]
    rw [evAct_tmul, ract_one, hpair, pairing_assoc, ← ract_mul]
    rfl
  · simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (S.foldLeftAct i.2) ?_
    exact congrArg (ract S.context.hom (S.flip m))
      ((congrArg (i.1 * ·) (app_inv_app_hom S.context.unit (1 : A))).trans (mul_one _))

/-- Two elbows on the first two of three strands, born from two elements. -/
lemma app_saddleInv_beside_right {e : A ⊗[k] A} {T : Finset (A × A)}
    (hT : e = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2) (n : space S.context.inv) (m : space S.context.hom) :
    app (compTensorRight (evMor S.context) (coevMor S.context) A).inv
        (tmk (evMor S.context ≫ coevMor S.context) (𝟙 A) (elbowForm S.context e n m)
          (pt (𝟙 A))) =
      ∑ i ∈ T, Gen.gen
        (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        ((ract S.context.inv n (opLin A i.1), ⟨⟩), (lact S.context.hom (opLin A i.2) m, ⟨⟩)) := by
  have h : ∀ p : A × A, app (compTensorRight (evMor S.context) (coevMor S.context) A).inv
      (tmk (evMor S.context ≫ coevMor S.context) (𝟙 A)
        (elbowForm S.context (p.1 ⊗ₜ[k] p.2) n m) (pt (𝟙 A))) = Gen.gen
        (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        ((ract S.context.inv n (opLin A p.1), ⟨⟩), (lact S.context.hom (opLin A p.2) m, ⟨⟩)) :=
    fun p => app_inv_gen (compTensorRight (evMor S.context) (coevMor S.context) A)
      ((ract S.context.inv n (opLin A p.1), lact S.context.hom (opLin A p.2) m), ⟨⟩)
  rw [hT]
  simp only [← h]
  simp only [elbowForm, LinearMap.mk₂_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  exact map_sum _ _ _

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- The elbows on the first two strands are read as a fold and a zigzag. -/
lemma flip_coherence₈ (m m'' : space S.context.hom) (n : space S.context.inv) :
    app (BicategoricalCoherence.iso
        (f := tensorHom (evMor S.context) (𝟙 A) ≫
          ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
            tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (g := foldLeft (evMor S.context) ≫ zigzagSnd (evMor S.context) (coevMor S.context))).hom
      (app (tensorHom (evMor S.context) (𝟙 A) ◁ (leftUnitor A).unit.hom ▷
          (tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context)))
        (app (BicategoricalCoherence.iso
            (f := (tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A)) ≫
              foldRight (a := A) (b := A) (evMor S.context))
            (g := tensorHom (evMor S.context) (𝟙 A) ≫ 𝟙 (tensorObj unit A) ≫
              tensorHom (coevMor S.context) (𝟙 A) ≫
                foldRight (a := A) (b := A) (evMor S.context))).hom
          (cmk _ _ (S.foldRightElt m)
            (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
              ((n, ⟨⟩), (m'', ⟨⟩)))))) =
      cmk _ _ (S.reflectedElt m n) (S.foldLeftElt m'') :=
  GenIso.app_gen (e := BicategoricalCoherence.iso
      (f := (tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A)) ≫
        foldRight (a := A) (b := A) (evMor S.context))
      (g := tensorHom (evMor S.context) (𝟙 A) ≫ 𝟙 (tensorObj unit A) ≫
        tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context)) ≪≫
    whiskerLeftIso (tensorHom (evMor S.context) (𝟙 A))
      (whiskerRightIso (leftUnitor A).unit
        (tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))) ≪≫
    BicategoricalCoherence.iso
      (f := tensorHom (evMor S.context) (𝟙 A) ≫
        ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
      (g := foldLeft (evMor S.context) ≫ zigzagSnd (evMor S.context) (coevMor S.context)))
    (((⟨⟩, (⟨⟩, m)), ⟨⟩), ((n, ⟨⟩), (m'', ⟨⟩)))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second side of the reversed cusp flip on a fold. -/
lemma app_flipSaddleCuspRev (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
      F.counit (unitPairing S.context n m))
    {T : Finset (A × A)} (hT : F.copairing = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2)
    (hs : d.saddle.inv = saddleInv S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst'.hom = S.cuspReflIso.hom) (m : space S.context.hom) :
    app d.flipSaddleCuspRev (S.foldRightElt m) =
      ∑ i ∈ T, S.foldLeftAct i.1 (ract S.context.hom (S.flip m) i.2) := by
  let G : space (S.context.hom ≫ S.context.inv) →ₗ[k] space (foldLeft (evMor S.context)) :=
    ∑ j ∈ T, (S.foldLeftAct j.1).comp ((ract S.context.hom (S.flip m)).comp
      ((LinearMap.mulLeft k j.2).comp (app S.context.unit.inv)))
  refine Eq.trans (app_leftUnitor_inv_comp_eq (p := S.context.hom) (p' := S.context.inv)
    (L := (app (compTensorRight (evMor S.context) (coevMor S.context) A).inv).comp
      (((tmk (evMor S.context ≫ coevMor S.context) (𝟙 A)).flip (pt (𝟙 A))).comp
        (elbowMap S.context (F.isBicentralTensor hF))))
    (G := G) (app S.context.unit.hom (1 : A)) ?_ ?_) ?_
  · refine (app_comp _ _ _).trans ((congrArg _ (app_inv_gen
      (tensorId (tensorObj A A) A) (PUnit.unit))).trans ((app_comp _ _ _).trans
        (congrArg _ ((app_tensorMap_tmk _ _ _ _).trans ?_))))
    rw [hs]
    exact congrArg (fun w => tmk (evMor S.context ≫ coevMor S.context) (𝟙 A) w _)
      (lact_one (evMor S.context ≫ coevMor S.context) _)
  · intro n m'
    rw [show ((app (compTensorRight (evMor S.context) (coevMor S.context) A).inv).comp
      (((tmk (evMor S.context ≫ coevMor S.context) (𝟙 A)).flip (pt (𝟙 A))).comp
        (elbowMap S.context (F.isBicentralTensor hF)))) (cmk S.context.hom S.context.inv n m') = _
      from (congrArg (fun w => app _ (tmk _ _ w _)) (elbowMap_cmk _ _ _ _)).trans
        (S.app_saddleInv_beside_right hT n m')]
    simp only [map_sum, G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    refine Eq.trans ?_
      (S.sum_pairing_spread F hF hinv S.foldLeftAct hT n (S.flip m) m')
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (app_bicategoricalComp _ _ _).trans ?_
    refine (congrArg (app _) (S.flip_coherence₈ m (lact S.context.hom (opLin A i.2) m')
      (ract S.context.inv n (opLin A i.1)))).trans ?_
    refine (app_comp _ _ _).trans ((congrArg (app _) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_)
    refine (app_rightUnitor_hom_cmk _ _ _).trans ?_
    refine congrArg (fun c => lact (foldLeft (evMor S.context)) c
      (S.foldLeftElt (lact S.context.hom (opLin A i.2) m'))) ?_
    rw [hc]
    refine (S.app_cuspReflIso_hom m _).trans ?_
    rw [unitPairing_balance]
  · simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (S.foldLeftAct i.1) ?_
    exact congrArg (ract S.context.hom (S.flip m))
      ((congrArg (i.2 * ·) (app_inv_app_hom S.context.unit (1 : A))).trans (mul_one _))

set_option synthInstance.maxSize 4096 in
/-- The reversed cusp flip holds. -/
theorem flipCuspSaddleRev_eq (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
      F.counit (unitPairing S.context n m))
    (hs : d.saddle.inv = saddleInv S.context (F.isBicentralTensor hF))
    (hs' : d.saddle'.hom = saddleHom S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst.inv = S.cuspIso.inv) (hc' : d.cuspFst'.hom = S.cuspReflIso.hom) :
    d.flipCuspSaddleRev = d.flipSaddleCuspRev := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset F.copairing
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨⟨⟩, ⟨⟩, m⟩, ⟨⟩⟩ := t
  refine (S.app_flipCuspSaddleRev d F hF hT hs' hc m).trans
    (Eq.trans ?_ (S.app_flipSaddleCuspRev d F hF hinv hT hs hc' m).symm)
  have h := congrArg (TensorProduct.lift
    (S.foldLeftAct.compl₂ (ract S.context.hom (S.flip m))))
    ((FrobeniusTriple.IsSymmetric.sum_swap_eq F hF hT).trans hT)
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₂_apply] using h

end Canon.StellarStructure
