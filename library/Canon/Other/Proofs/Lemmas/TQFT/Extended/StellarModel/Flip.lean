import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.CuspReflected
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Morse

/-!
# The cusp flips of a stellar algebra

Both sides of a cusp flip are evaluated on the strands folded with one element of the context.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- A cell born on the right of a 1-morphism, then a further cell. -/
lemma app_rightUnitor_inv_comp {f h i : A ⟶ B} {g : B ⟶ B} [BicategoricalCoherence (f ≫ g) h]
    (η : 𝟙 B ⟶ g) (θ : h ⟶ i) (x : space f) :
    app ((ρ_ f).inv ≫ f ◁ η ⊗≫ θ) x =
      app θ (app (BicategoricalCoherence.iso (f := f ≫ g) (g := h)).hom
        (cmk f g (app η (1 : B)) x)) := by
  rw [app_comp, app_rightUnitor_inv, app_bicategoricalComp]
  exact congrArg (fun z => app θ (app _ z)) (app_whiskerLeft_cmk _ _ _ _ _)

/-- A cell whose value at the unit comes linearly from an element of a composite may be evaluated
on the generators of that composite. -/
lemma app_rightUnitor_inv_comp_eq {f h i : A ⟶ B} {g : B ⟶ B} [BicategoricalCoherence (f ≫ g) h]
    {C D E : Alg2 k} {p : C ⟶ D} {p' : D ⟶ E} {η : 𝟙 B ⟶ g} {θ : h ⟶ i} {x : space f}
    {L : space (p ≫ p') →ₗ[k] space g} {G : space (p ≫ p') →ₗ[k] space i} (q : space (p ≫ p'))
    (hη : app η (1 : B) = L q)
    (hθ : ∀ y z, app θ (app (BicategoricalCoherence.iso (f := f ≫ g) (g := h)).hom
      (cmk f g (L (cmk p p' y z)) x)) = G (cmk p p' y z)) :
    app ((ρ_ f).inv ≫ f ◁ η ⊗≫ θ) x = G q := by
  rw [app_rightUnitor_inv_comp, hη]
  exact LinearMap.congr_fun
    (f := (app θ).comp ((app (BicategoricalCoherence.iso (f := f ≫ g) (g := h)).hom).comp
      (((cmk f g).flip x).comp L))) (cmk_ext _ _ hθ) q

/-- A cell born on the left of a 1-morphism, then a further cell. -/
lemma app_leftUnitor_inv_comp {f h i : A ⟶ B} {g : A ⟶ A} [BicategoricalCoherence (g ≫ f) h]
    (η : 𝟙 A ⟶ g) (θ : h ⟶ i) (x : space f) :
    app ((λ_ f).inv ≫ η ▷ f ⊗≫ θ) x =
      app θ (app (BicategoricalCoherence.iso (f := g ≫ f) (g := h)).hom
        (cmk g f x (app η (1 : A)))) := by
  rw [app_comp, app_leftUnitor_inv, app_bicategoricalComp]
  exact congrArg (fun z => app θ (app _ z)) (app_whiskerRight_cmk _ _ _ _ _)

/-- A cell born between two 1-morphisms, whose value at the unit comes linearly from an element of
a composite, may be evaluated on the generators of that composite. -/
lemma app_middle_comp_eq {C D P Q : Alg2 k} {f : A ⟶ C} {g : C ⟶ B} {j : C ⟶ C}
    {h i : A ⟶ B} [BicategoricalCoherence (f ≫ j ≫ g) h] {p : P ⟶ D} {p' : D ⟶ Q} {η : 𝟙 C ⟶ j}
    {θ : h ⟶ i} {x : space f} {y : space g} {L : space (p ≫ p') →ₗ[k] space j}
    {G : space (p ≫ p') →ₗ[k] space i} (q : space (p ≫ p')) (hη : app η (1 : C) = L q)
    (hθ : ∀ u v, app θ (app (BicategoricalCoherence.iso (f := f ≫ j ≫ g) (g := h)).hom
      (cmk f (j ≫ g) (cmk j g y (L (cmk p p' u v))) x)) = G (cmk p p' u v)) :
    app (f ◁ η ▷ g ⊗≫ θ) (cmk f (𝟙 C ≫ g) (cmk (𝟙 C) g y (1 : C)) x) = G q := by
  refine (app_bicategoricalComp _ _ _).trans ((congrArg (fun z => app θ (app _ z))
    ((app_whiskerLeft_cmk _ _ _ _ _).trans (congrArg (fun z => cmk f (j ≫ g) z x)
      ((app_whiskerRight_cmk _ _ _ _ _).trans (congrArg (cmk j g y) hη))))).trans ?_)
  exact LinearMap.congr_fun
    (f := (app θ).comp ((app (BicategoricalCoherence.iso (f := f ≫ j ≫ g) (g := h)).hom).comp
      (((cmk f (j ≫ g)).flip x).comp ((cmk j g y).comp L)))) (cmk_ext _ _ hθ) q

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2 Bord2 Bord2.ElbowCells
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- Three strands folded on the left, with an element of the context. -/
noncomputable abbrev foldLeftElt (m : space S.context.hom) :
    space (foldLeft (evMor S.context)) :=
  Gen.gen (M := foldLeft (evMor S.context)) (⟨⟩, (m, ⟨⟩))

/-- Three strands folded on the right, with an element of the context. -/
noncomputable abbrev foldRightElt (m : space S.context.hom) :
    space (foldRight (a := A) (b := A) (evMor S.context)) :=
  Gen.gen (M := foldRight (a := A) (b := A) (evMor S.context)) ((⟨⟩, (⟨⟩, m)), ⟨⟩)

/-- The fold on the right, as a linear map. -/
noncomputable def foldRightMap :
    space S.context.hom →ₗ[k] space (foldRight (a := A) (b := A) (evMor S.context)) :=
  ((cmk (associator A A A).hom (tensorHom (𝟙 A) (evMor S.context) ≫ (rightUnitor A).inv)).flip
    (pt _)).comp ((cmk (tensorHom (𝟙 A) (evMor S.context)) (rightUnitor A).inv (pt _)).comp
      ((tmk (𝟙 A) (evMor S.context) (pt (𝟙 A))).comp (evElt S.context).toLinearMap))

/-- Elements of the algebra acting on the fold on the right. -/
noncomputable def foldRightAct : A →ₗ[k] space S.context.hom →ₗ[k]
    space (foldRight (a := A) (b := A) (evMor S.context)) :=
  (lact (foldRight (a := A) (b := A) (evMor S.context))).compl₂ S.foldRightMap

set_option backward.isDefEq.respectTransparency false in
/-- A product in three strands moves across the fold on the right. -/
lemma ract_foldRightElt (x y z : A) (m : space S.context.hom) :
    ract (foldRight (a := A) (b := A) (evMor S.context)) (S.foldRightElt m)
      ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
    lact _ x (S.foldRightElt (evAct S.context (y ⊗ₜ[k] z) m)) := by
  refine (ract_cmk _ _ _ _ _).trans ?_
  refine (congrArg (cmk _ _ _) (ract_pt _ _)).trans ?_
  refine (cmk_ract _ _ _ _ _).symm.trans ?_
  refine Eq.trans ?_ (lact_cmk _ _ _ _ _).symm
  refine congrArg (fun w => cmk _ _ w _) ?_
  refine (ract_cmk _ _ _ _ _).trans (Eq.trans ?_ (lact_cmk _ _ _ _ _).symm)
  have h : ract (tensorBimodule (𝟙 A) (evMor S.context))
      (tmk (𝟙 A) (evMor S.context) (pt (𝟙 A)) (evElt S.context m)) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      lact (tensorBimodule (𝟙 A) (evMor S.context)) (x ⊗ₜ[k] (1 : k))
        (tmk (𝟙 A) (evMor S.context) (pt (𝟙 A))
          (evElt S.context (evAct S.context (y ⊗ₜ[k] z) m))) := by
    refine (ract_tmk (𝟙 A) (evMor S.context) _ _ _ _).trans
      (Eq.trans ?_ (lact_tmk (𝟙 A) (evMor S.context) _ _ _ _).symm)
    refine congrArg₂ (fun u v => tmk (𝟙 A) (evMor S.context) u v) ?_
        (lact_one (evMor S.context) _).symm
    exact (ract_id (1 : A) x).trans ((one_mul x).trans ((mul_one x).symm.trans
      (lact_id x (1 : A)).symm))
  refine (congrArg (cmk (tensorHom (𝟙 A) (evMor S.context)) (rightUnitor A).inv _) h).trans ?_
  refine (cmk_ract _ _ _ _ _).symm.trans ?_
  refine congrArg (fun w => cmk _ _ w _) ?_
  refine (ract_pt _ _).trans (congrArg (fun c => lact _ c (pt _)) ?_)
  exact one_smul k x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- The zigzag born beside the fold on the left, rebracketed. -/
lemma flip_coherence₁ (m' : space S.context.hom) (n : space S.context.inv)
    (m : space S.context.hom) :
    app (BicategoricalCoherence.iso
        (f := foldLeft (evMor S.context) ≫ zigzagSnd (evMor S.context) (coevMor S.context))
        (g := tensorHom (evMor S.context) (𝟙 A) ≫ ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))).hom
      (cmk _ _ (S.reflectedElt m' n) (S.foldLeftElt m)) =
      Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫
          ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (((((⟨⟩, (⟨⟩, m')), ⟨⟩), (n, ⟨⟩)), (⟨⟩, ⟨⟩)), (m, ⟨⟩)) :=
  GenIso.app_gen (e := BicategoricalCoherence.iso
        (f := foldLeft (evMor S.context) ≫ zigzagSnd (evMor S.context) (coevMor S.context))
        (g := tensorHom (evMor S.context) (𝟙 A) ≫ ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context)))
    (((((⟨⟩, (⟨⟩, m')), ⟨⟩), (n, ⟨⟩)), ⟨⟩), (⟨⟩, (m, ⟨⟩)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- The unit beside the saddle is removed and the two elbows are brought together. -/
lemma flip_coherence₂ (m' : space S.context.hom) (n : space S.context.inv)
    (m : space S.context.hom) :
    app (BicategoricalCoherence.iso
        (f := tensorHom (evMor S.context) (𝟙 A) ≫ 𝟙 (tensorObj unit A) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (g := (tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A)) ≫
          foldRight (a := A) (b := A) (evMor S.context))).hom
      (cmk _ _ (app ((leftUnitor A).unit.inv ▷
          (tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context)))
          (Gen.gen (M := ((leftUnitor A).hom ≫ (leftUnitor A).inv) ≫
              tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
            ((((⟨⟩, (⟨⟩, m')), ⟨⟩), (n, ⟨⟩)), (⟨⟩, ⟨⟩))))
        (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A)) (m, ⟨⟩))) =
      cmk (tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        (foldRight (a := A) (b := A) (evMor S.context)) (S.foldRightElt m')
        (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
          ((n, ⟨⟩), (m, ⟨⟩))) := by
  refine (congrArg (app _) (app_whiskerLeft_cmk _ _ _ _ _).symm).trans ?_
  exact GenIso.app_gen (e := whiskerLeftIso (tensorHom (evMor S.context) (𝟙 A))
      (whiskerRightIso (leftUnitor A).unit.symm
        (tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))) ≪≫
      BicategoricalCoherence.iso
        (f := tensorHom (evMor S.context) (𝟙 A) ≫ 𝟙 (tensorObj unit A) ≫
          tensorHom (coevMor S.context) (𝟙 A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (g := (tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A)) ≫
          foldRight (a := A) (b := A) (evMor S.context)))
    (((((⟨⟩, (⟨⟩, m')), ⟨⟩), (n, ⟨⟩)), (⟨⟩, ⟨⟩)), (m, ⟨⟩))

/-- Two elbows beside a strand, brought together. -/
lemma compTensorRight_elbows (n : space S.context.inv) (m : space S.context.hom) :
    app (compTensorRight (evMor S.context) (coevMor S.context) A).hom
      (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        ((n, ⟨⟩), (m, ⟨⟩))) =
      tmk (evMor S.context ≫ coevMor S.context) (𝟙 A)
        (cmk (evMor S.context) (coevMor S.context) (coevElt S.context n) (evElt S.context m))
        (pt (𝟙 A)) :=
  GenIso.app_gen (e := compTensorRight (evMor S.context) (coevMor S.context) A)
    ((n, ⟨⟩), (m, ⟨⟩))

set_option backward.isDefEq.respectTransparency false in
/-- A saddle separates two elbows beside a strand. -/
lemma app_saddle_beside {e : A ⊗[k] A} {he : IsBicentralTensor k e}
    {σ : evMor S.context ≫ coevMor S.context ⟶ 𝟙 (tensorObj A A)}
    (hs : σ = saddleHom S.context he) (n : space S.context.inv) (m : space S.context.hom) :
    app ((compTensorRight (evMor S.context) (coevMor S.context) A).hom ≫
        tensorHom₂ σ (𝟙 (𝟙 A)) ≫ (tensorId (tensorObj A A) A).hom)
      (Gen.gen (M := tensorHom (evMor S.context) (𝟙 A) ≫ tensorHom (coevMor S.context) (𝟙 A))
        ((n, ⟨⟩), (m, ⟨⟩))) =
      ((TensorProduct.map (saddleFactor S.context n m) LinearMap.id e) ⊗ₜ[k] (1 : A) :
        (A ⊗[k] A) ⊗[k] A) := by
  refine (app_comp _ _ _).trans ((congrArg _ (S.compTensorRight_elbows n m)).trans ?_)
  refine (app_comp _ _ _).trans ((congrArg _ (app_tensorMap_tmk σ (𝟙 (𝟙 A)) _ _)).trans ?_)
  subst hs
  show _ = ((TensorProduct.map (saddleFactor S.context n m) LinearMap.id e) ⊗ₜ[k] (1 : A))
  rw [← saddleMap_cmk]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
/-- The identity left after a saddle is absorbed by the fold on the right. -/
lemma flip_coherence₃ (m' : space S.context.hom) (p : (A ⊗[k] A) ⊗[k] A) :
    app (BicategoricalCoherence.iso
        (f := 𝟙 (tensorObj (tensorObj A A) A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (g := foldRight (a := A) (b := A) (evMor S.context))).hom
      (cmk _ _ (S.foldRightElt m') p) =
      ract (foldRight (a := A) (b := A) (evMor S.context)) (S.foldRightElt m') p := by
  have h : cmk (𝟙 (tensorObj (tensorObj A A) A)) (foldRight (a := A) (b := A) (evMor S.context))
      (S.foldRightElt m') p = ract _ (Gen.gen (M := 𝟙 (tensorObj (tensorObj A A) A) ≫
        foldRight (a := A) (b := A) (evMor S.context)) (((⟨⟩, (⟨⟩, m')), ⟨⟩), ⟨⟩)) p :=
    ((ract_cmk _ _ _ _ _).trans (congrArg (cmk _ _ _)
      ((ract_id (A := tensorObj (tensorObj A A) A) _ p).trans
        (one_mul (p : (tensorObj (tensorObj A A) A : Alg2 k)))))).symm
  refine (congrArg _ h).trans ((app_ract _ _ _).trans ?_)
  exact congrArg (fun w => ract _ w p) (GenIso.app_gen (e := BicategoricalCoherence.iso
        (f := 𝟙 (tensorObj (tensorObj A A) A) ≫ foldRight (a := A) (b := A) (evMor S.context))
        (g := foldRight (a := A) (b := A) (evMor S.context))) (((⟨⟩, (⟨⟩, m')), ⟨⟩), ⟨⟩))

section Trace

variable (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
  (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
    F.counit (unitPairing S.context n m))
include hF hinv

/-- A pairing spread over the copairing moves to the second factor. -/
lemma sum_pairing_spread {X : Type*} [AddCommGroup X] [Module k X]
    (Φ : A →ₗ[k] space S.context.hom →ₗ[k] X) {T : Finset (A × A)}
    (hT : F.copairing = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2) (n : space S.context.inv)
    (M m' : space S.context.hom) :
    ∑ i ∈ T, Φ (unitPairing S.context n (lact S.context.hom (opLin A i.1) M))
        (lact S.context.hom (opLin A i.2) m') =
      ∑ j ∈ T, Φ j.1 (ract S.context.hom M (j.2 * unitPairing S.context n m')) := by
  have h : ∀ j : A × A,
      ract S.context.hom M (j.2 * unitPairing S.context n m') =
        ∑ i ∈ T, F.counit (j.2 * unitPairing S.context n (lact S.context.hom (opLin A i.1) M)) •
          lact S.context.hom (opLin A i.2) m' := fun j => by
    rw [ract_mul, ← pairing_assoc, ← (opLin A).apply_symm_apply
      (counitPairing S.context (ract S.context.hom M j.2) n),
      ← sum_trace_smul' S.context F hinv hT hF n (ract S.context.hom M j.2)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
    rw [unitPairing_balance, ← ract_lact, unitPairing_ract]
    exact hF _ _
  simp only [h, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← F.sum_counit_mul_smul hT
    (unitPairing S.context n (lact S.context.hom (opLin A i.1) M))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end Trace

variable (d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
  (coevMor S.context))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first side of the cusp flip on a fold. -/
lemma app_flipCuspSaddle (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
      F.counit (unitPairing S.context n m))
    {T : Finset (A × A)} (hT : F.copairing = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2)
    (hs : d.saddle.hom = saddleHom S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst'.inv = S.cuspReflIso.inv) (m : space S.context.hom) :
    app d.flipCuspSaddle (S.foldLeftElt m) =
      ∑ i ∈ T, S.foldRightAct i.1 (lact S.context.hom (opLin A i.2) (S.flip m)) := by
  let G : space (S.context.hom ≫ S.context.inv) →ₗ[k]
      space (foldRight (a := A) (b := A) (evMor S.context)) :=
    ∑ j ∈ T, (S.foldRightAct j.1).comp (S.flip.comp ((ract S.context.hom m).comp
      ((LinearMap.mulLeft k j.2).comp (app S.context.unit.inv))))
  refine Eq.trans (app_rightUnitor_inv_comp_eq (p := S.context.hom) (p' := S.context.inv)
    (L := (app S.reflectIso.inv).comp S.cuspInvMap) (G := G)
    (app S.context.unit.hom (1 : A)) ?_ ?_) ?_
  · rw [hc]; exact S.app_cuspReflIso_inv 1
  · intro n m'
    refine (app_bicategoricalComp _ _ _).trans ?_
    refine (app_bicategoricalComp _ _ _).trans ?_
    rw [LinearMap.comp_apply, app_reflectIso_inv_cuspInvMap]
    refine (congrArg (fun w => app _ (app _ (app _ (app _ (app _ w)))))
        (S.flip_coherence₁ (S.flip m') n m)).trans ?_
    refine (congrArg (fun w => app _ (app _ (app _ (app _ w))))
        (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
    refine (congrArg (fun w => app _ (app _ (app _ w)))
      (S.flip_coherence₂ (S.flip m') n m)).trans ?_
    refine (congrArg (fun w => app _ (app _ w)) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
    refine (congrArg (fun w => app _ (app _ (cmk _ _ _ w))) (S.app_saddle_beside hs n m)).trans ?_
    refine (app_id _).trans ?_
    refine (S.flip_coherence₃ (S.flip m') _).trans ?_
    simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    refine Eq.trans ?_ (S.sum_pairing_spread F hF hinv (S.foldRightAct.compl₂ S.flip) hT n m m')
    rw [hT, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, saddleFactor_apply, LinearMap.id_apply, ract_foldRightElt,
      evAct_tmul, LinearMap.compl₂_apply, flip_lact]
    exact congrArg (fun u => S.foldRightAct _ u) (lact_one S.context.hom _)
  · simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (S.foldRightAct i.1) ?_
    rw [← flip_ract]
    exact congrArg (fun c => S.flip (ract S.context.hom m c))
      ((congrArg (i.2 * ·) (app_inv_app_hom S.context.unit (1 : A))).trans (mul_one _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
/-- The unit of the associator beside the fold on the left, rebracketed. -/
lemma flip_coherence₄ (m : space S.context.hom) :
    app (BicategoricalCoherence.iso
        (f := ((associator A A A).hom ≫ (associator A A A).inv) ≫ foldLeft (evMor S.context))
        (g := (associator A A A).hom ≫ 𝟙 (tensorObj A (tensorObj A A)) ≫
          (associator A A A).inv ≫ foldLeft (evMor S.context))).hom
      (cmk _ _ (S.foldLeftElt m) (app (associator A A A).unit.hom
        (1 : (tensorObj (tensorObj A A) A : Alg2 k)))) =
      cmk (associator A A A).hom _ (cmk (𝟙 (tensorObj A (tensorObj A A)))
          ((associator A A A).inv ≫ foldLeft (evMor S.context))
          (cmk (associator A A A).inv _ (S.foldLeftElt m) (pt _))
          (1 : (tensorObj A (tensorObj A A) : Alg2 k)))
        (pt _) := by
  refine (congrArg (app _) (app_whiskerRight_cmk _ _ _ _ _).symm).trans ?_
  exact GenIso.app_gen (e := whiskerRightIso (associator A A A).unit (foldLeft (evMor S.context)) ≪≫
      BicategoricalCoherence.iso
        (f := ((associator A A A).hom ≫ (associator A A A).inv) ≫ foldLeft (evMor S.context))
        (g := (associator A A A).hom ≫ 𝟙 (tensorObj A (tensorObj A A)) ≫
          (associator A A A).inv ≫ foldLeft (evMor S.context))) ((⟨⟩, (m, ⟨⟩)), ⟨⟩)

/-- Two elbows on the last two of three strands, born from two elements. -/
lemma app_saddleInv_beside {e : A ⊗[k] A} {T : Finset (A × A)}
    (hT : e = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2) (n : space S.context.inv) (m : space S.context.hom) :
    app (compTensorLeft A (evMor S.context) (coevMor S.context)).inv
        (tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) (pt (𝟙 A))
          (elbowForm S.context e n m)) =
      ∑ i ∈ T, Gen.gen
        (M := tensorHom (𝟙 A) (evMor S.context) ≫ tensorHom (𝟙 A) (coevMor S.context))
        ((⟨⟩, ract S.context.inv n (opLin A i.1)), (⟨⟩, lact S.context.hom (opLin A i.2) m)) := by
  have h : ∀ p : A × A, app (compTensorLeft A (evMor S.context) (coevMor S.context)).inv
      (tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) (pt (𝟙 A))
        (elbowForm S.context (p.1 ⊗ₜ[k] p.2) n m)) = Gen.gen
        (M := tensorHom (𝟙 A) (evMor S.context) ≫ tensorHom (𝟙 A) (coevMor S.context))
        ((⟨⟩, ract S.context.inv n (opLin A p.1)), (⟨⟩, lact S.context.hom (opLin A p.2) m)) :=
    fun p => app_inv_gen (compTensorLeft A (evMor S.context) (coevMor S.context))
      (⟨⟩, (ract S.context.inv n (opLin A p.1), lact S.context.hom (opLin A p.2) m))
  rw [hT]
  simp only [← h]
  simp only [elbowForm, LinearMap.mk₂_apply, map_sum]
  exact map_sum _ _ _

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- The elbows on the last two strands are read as a fold and a zigzag. -/
lemma flip_coherence₅ (m m'' : space S.context.hom) (n : space S.context.inv) :
    app (BicategoricalCoherence.iso
        (f := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
          ((rightUnitor A).inv ≫ (rightUnitor A).hom) ≫
            tensorHom (𝟙 A) (coevMor S.context) ≫ (associator A A A).inv ≫
              foldLeft (evMor S.context))
        (g := foldRight (a := A) (b := A) (evMor S.context) ≫
          zigzagFst (evMor S.context) (coevMor S.context))).hom
      (app (((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ◁
          (rightUnitor A).counit.inv ▷ (tensorHom (𝟙 A) (coevMor S.context) ≫
            (associator A A A).inv ≫ foldLeft (evMor S.context)))
        (app (BicategoricalCoherence.iso
            (f := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
              tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
                foldLeft (evMor S.context))
            (g := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
              𝟙 (tensorObj A unit) ≫ tensorHom (𝟙 A) (coevMor S.context) ≫
                (associator A A A).inv ≫ foldLeft (evMor S.context))).hom
          (Gen.gen (M := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
              tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
                foldLeft (evMor S.context))
            ((((⟨⟩, (m, ⟨⟩)), ⟨⟩), ((⟨⟩, n), (⟨⟩, m''))), ⟨⟩)))) =
      cmk _ _ (S.cuspElt m n) (S.foldRightElt m'') :=
  GenIso.app_gen (e := BicategoricalCoherence.iso
      (f := (associator A A A).hom ≫ (tensorHom (𝟙 A) (evMor S.context) ≫
        tensorHom (𝟙 A) (coevMor S.context)) ≫ (associator A A A).inv ≫
          foldLeft (evMor S.context))
      (g := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
        𝟙 (tensorObj A unit) ≫ tensorHom (𝟙 A) (coevMor S.context) ≫
          (associator A A A).inv ≫ foldLeft (evMor S.context)) ≪≫
    whiskerLeftIso ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context))
      (whiskerRightIso (rightUnitor A).counit.symm (tensorHom (𝟙 A) (coevMor S.context) ≫
        (associator A A A).inv ≫ foldLeft (evMor S.context))) ≪≫
    BicategoricalCoherence.iso
      (f := ((associator A A A).hom ≫ tensorHom (𝟙 A) (evMor S.context)) ≫
        ((rightUnitor A).inv ≫ (rightUnitor A).hom) ≫
          tensorHom (𝟙 A) (coevMor S.context) ≫ (associator A A A).inv ≫
            foldLeft (evMor S.context))
      (g := foldRight (a := A) (b := A) (evMor S.context) ≫
        zigzagFst (evMor S.context) (coevMor S.context)))
    ((((⟨⟩, (m, ⟨⟩)), ⟨⟩), ((⟨⟩, n), (⟨⟩, m''))), ⟨⟩)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second side of the cusp flip on a fold. -/
lemma app_flipSaddleCusp (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    {T : Finset (A × A)} (hT : F.copairing = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2)
    (hs : d.saddle'.inv = saddleInv S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst.hom = S.cuspIso.hom) (m : space S.context.hom) :
    app d.flipSaddleCusp (S.foldLeftElt m) =
      ∑ i ∈ T, S.foldRightAct i.1 (lact S.context.hom (opLin A i.2) (S.flip m)) := by
  let G : space (S.context.hom ≫ S.context.inv) →ₗ[k]
      space (foldRight (a := A) (b := A) (evMor S.context)) :=
    ∑ j ∈ T, (S.foldRightAct j.1).comp ((lact S.context.hom (opLin A j.2)).comp
      ((ract S.context.hom (S.flip m)).comp (app S.context.unit.inv)))
  refine (app_leftUnitor_inv_comp _ _ _).trans ?_
  refine (congrArg (app _) (S.flip_coherence₄ m)).trans ?_
  refine Eq.trans (app_middle_comp_eq (p := S.context.hom) (p' := S.context.inv)
    (L := (app (compTensorLeft A (evMor S.context) (coevMor S.context)).inv).comp
      ((tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) (pt (𝟙 A))).comp
        (elbowMap S.context (F.isBicentralTensor hF))))
    (G := G) (app S.context.unit.hom (1 : A)) ?_ ?_) ?_
  · refine (app_comp _ _ _).trans ((congrArg _ (app_inv_gen
      (tensorId A (tensorObj A A)) (PUnit.unit))).trans ((app_comp _ _ _).trans
        (congrArg _ ((app_tensorMap_tmk _ _ _ _).trans ?_))))
    rw [hs]
    exact congrArg (tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) _)
      (lact_one (evMor S.context ≫ coevMor S.context) _)
  · intro n m'
    rw [show ((app (compTensorLeft A (evMor S.context) (coevMor S.context)).inv).comp
      ((tmk (𝟙 A) (evMor S.context ≫ coevMor S.context) (pt (𝟙 A))).comp
        (elbowMap S.context (F.isBicentralTensor hF)))) (cmk S.context.hom S.context.inv n m') = _
      from (congrArg (fun w => app _ (tmk _ _ _ w)) (elbowMap_cmk _ _ _ _)).trans
        (S.app_saddleInv_beside hT n m')]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine (Finset.sum_congr rfl (g := fun i => S.foldRightAct
      (i.1 * unitPairing S.context (S.flipInv n) m) (lact S.context.hom (opLin A i.2) m'))
      fun i _ => ?_).trans ?_
    · refine (app_bicategoricalComp _ _ _).trans ?_
      refine (congrArg (app _) (S.flip_coherence₅ m (lact S.context.hom (opLin A i.2) m')
        (ract S.context.inv n (opLin A i.1)))).trans ?_
      refine (app_comp _ _ _).trans ((congrArg (app _) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_)
      refine (app_rightUnitor_hom_cmk _ _ _).trans ?_
      refine congrArg (fun c => lact (foldRight (a := A) (b := A) (evMor S.context)) c
        (S.foldRightElt (lact S.context.hom (opLin A i.2) m'))) ?_
      rw [hc]
      refine (S.app_cuspIso_hom_cuspElt m _).trans ?_
      rw [flipInv_ract, unitPairing_lact]
    simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
    set c := unitPairing S.context (S.flipInv n) m with hcdef
    have hmove := congrArg (TensorProduct.lift (S.foldRightAct.compl₂
      (((lact S.context.hom).flip m').comp (opLin A).toLinearMap)))
      (F.isBicentralTensor hF 1 c)
    rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one, hT, Finset.sum_mul,
      Finset.mul_sum] at hmove
    simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.flip_apply] at hmove
    refine hmove.trans (Finset.sum_congr rfl fun i _ => congrArg (S.foldRightAct i.1) ?_)
    rw [opLin_mul, lact_mul]
    refine congrArg (lact S.context.hom (opLin A i.2)) ?_
    have hpair : opLin A c = counitPairing S.context (S.flip m) n := by
      rw [S.counitPairing_eq, flip_flip]
    rw [hpair, pairing_assoc]
    rfl
  · simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (S.foldRightAct i.1) ?_
    exact congrArg (lact S.context.hom (opLin A i.2))
      ((congrArg (ract S.context.hom (S.flip m)) (app_inv_app_hom S.context.unit (1 : A))).trans
        (ract_one S.context.hom _))

set_option synthInstance.maxSize 4096 in
/-- The cusp flip holds. -/
theorem flipCuspSaddle_eq (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
    (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
      F.counit (unitPairing S.context n m))
    (hs : d.saddle.hom = saddleHom S.context (F.isBicentralTensor hF))
    (hs' : d.saddle'.inv = saddleInv S.context (F.isBicentralTensor hF))
    (hc : d.cuspFst.hom = S.cuspIso.hom) (hc' : d.cuspFst'.inv = S.cuspReflIso.inv) :
    d.flipCuspSaddle = d.flipSaddleCusp := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset F.copairing
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨⟩, m, ⟨⟩⟩ := t
  exact (S.app_flipCuspSaddle d F hF hinv hT hs hc' m).trans
    (S.app_flipSaddleCusp d F hF hT hs' hc m).symm

end Canon.StellarStructure
