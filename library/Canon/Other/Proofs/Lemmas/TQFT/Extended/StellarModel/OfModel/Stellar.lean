import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.SurjectivePairing
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Pairing

/-!
# The stellar structure of a cusp and two twists

Two elbows, read as bimodules between an algebra and its opposite, with an invertible cusp and two
involutive twists for which the swallowtails hold, form a Morita context with a stellar structure:
the pairings are values of the cusp and the twists give the isomorphism with the conjugate.

## Main definitions

* `Canon.Alg2.ElbowCusp`: a cusp and twists with these laws.
* `Canon.Alg2.ElbowCusp.stellar`: the stellar structure.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k}

/-- An invertible cusp and twists on two elbows, satisfying the swallowtails and squaring to the
syllepsis. -/
structure ElbowCusp (M : tensorObj A A ⟶ (unit : Alg2 k))
    (N : (unit : Alg2 k) ⟶ tensorObj A A) where
  /-- The cusp. -/
  cusp : zigzagFst M N ≅ 𝟙 A
  /-- The twist of the evaluation. -/
  evTwist : M ≅ braiding A A ≫ M
  /-- The twist of the coevaluation. -/
  coevTwist : N ≅ N ≫ braiding A A
  evTwist_twice : evTwist.hom ≫ braiding A A ◁ evTwist.hom = (evBraidTwice M).hom
  coevTwist_twice : coevTwist.hom ≫ coevTwist.hom ▷ braiding A A = (coevBraidTwice N).hom
  swallowtail : (ρ_ N).inv ≫ N ◁ ((tensorId A A).inv ≫ tensorHom₂ (𝟙 (𝟙 A)) cusp.inv) ≫
    swallowtailRest cusp evTwist coevTwist = 𝟙 N
  swallowtailEv : (λ_ M).inv ≫ ((tensorId A A).inv ≫ tensorHom₂ cusp.inv (𝟙 (𝟙 A))) ▷ M ≫
    swallowtailEvRest cusp evTwist coevTwist = 𝟙 M

/-- Bimodules between an algebra and its opposite with the elements and actions of two elbows. -/
structure ElbowReading (M : tensorObj A A ⟶ (unit : Alg2 k))
    (N : (unit : Alg2 k) ⟶ tensorObj A A) where
  /-- The bimodule of the evaluation. -/
  hom : A ⟶ opp A
  /-- The bimodule of the coevaluation. -/
  inv : opp A ⟶ A
  /-- The elements of the evaluation. -/
  homElt : space M ≃ₗ[k] space hom
  /-- The elements of the coevaluation. -/
  invElt : space N ≃ₗ[k] space inv
  lact_homElt : ∀ a m, lact hom (opLin A a) (homElt m) = homElt (ract M m ((1 : A) ⊗ₜ[k] a))
  ract_homElt : ∀ m a, ract hom (homElt m) a = homElt (ract M m (a ⊗ₜ[k] (1 : A)))
  lact_invElt : ∀ a n, lact inv a (invElt n) = invElt (lact N (a ⊗ₜ[k] (1 : A)) n)
  ract_invElt : ∀ n a, ract inv (invElt n) (opLin A a) = invElt (lact N ((1 : A) ⊗ₜ[k] a) n)

/-- Any two elbows read through their own elements. -/
noncomputable def unbentReading (M : tensorObj A A ⟶ (unit : Alg2 k))
    (N : (unit : Alg2 k) ⟶ tensorObj A A) : ElbowReading M N where
  hom := unbendEv M
  inv := unbendCoev N
  homElt := unbendEvElt M
  invElt := unbendCoevElt N
  lact_homElt := lact_unbendEvElt M
  ract_homElt := ract_unbendEvElt M
  lact_invElt := lact_unbendCoevElt N
  ract_invElt := ract_unbendCoevElt N

namespace ElbowCusp

variable {M : tensorObj A A ⟶ (unit : Alg2 k)} {N : (unit : Alg2 k) ⟶ tensorObj A A}
  (c : ElbowCusp M N) (r : ElbowReading M N)

/-- The twist of the evaluation, on elements. -/
noncomputable abbrev flipMap : space M ≃ₗ[k] space M := evTwistEquiv c.evTwist

/-- The twist of the coevaluation, on elements. -/
noncomputable abbrev flipInvMap : space N ≃ₗ[k] space N := coevTwistEquiv c.coevTwist

lemma flipMap_flipMap (m : space M) : c.flipMap (c.flipMap m) = m :=
  evTwistEquiv_evTwistEquiv _ c.evTwist_twice m

lemma flipInvMap_flipInvMap (n : space N) : c.flipInvMap (c.flipInvMap n) = n :=
  coevTwistEquiv_coevTwistEquiv _ c.coevTwist_twice n

/-- The pairing into the algebra: the cusp after a twist. -/
noncomputable def fstPairing : space r.inv →ₗ[k] space r.hom →ₗ[k] A :=
  (cuspPairing c.cusp).compl₁₂ (r.invElt.symm ≪≫ₗ c.flipInvMap).toLinearMap
    r.homElt.symm.toLinearMap

lemma fstPairing_elt (n : space N) (m : space M) :
    c.fstPairing r (r.invElt n) (r.homElt m) = cuspPairing c.cusp (c.flipInvMap n) m := by
  show cuspPairing c.cusp (c.flipInvMap (r.invElt.symm (r.invElt n)))
    (r.homElt.symm (r.homElt m)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The pairing into the opposite algebra: the other twist and the cusp, read in the opposite. -/
noncomputable def sndPairing : space r.hom →ₗ[k] space r.inv →ₗ[k] opp A :=
  (((cuspPairing c.cusp).compl₁₂ r.invElt.symm.toLinearMap
    (r.homElt.symm ≪≫ₗ c.flipMap).toLinearMap).compr₂ (opLin A).toLinearMap).flip

lemma sndPairing_elt (m : space M) (n : space N) :
    c.sndPairing r (r.homElt m) (r.invElt n) =
      opLin A (cuspPairing c.cusp n (c.flipMap m)) := by
  show opLin A (cuspPairing c.cusp (r.invElt.symm (r.invElt n))
    (c.flipMap (r.homElt.symm (r.homElt m)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The two pairings are associative and surjective. -/
noncomputable def surjectivePairing : SurjectivePairing r.hom r.inv where
  fst := c.fstPairing r
  snd := c.sndPairing r
  fst_lact a n m := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.lact_invElt, fstPairing_elt, fstPairing_elt, coevTwistEquiv_lact,
      Algebra.TensorProduct.comm_tmul, cuspPairing_lact]
  fst_ract n m a := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.ract_homElt, fstPairing_elt, fstPairing_elt, cuspPairing_ract]
  fst_balance n b m := by
    obtain ⟨b, rfl⟩ := (opLin A).surjective b
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.ract_invElt, r.lact_homElt, fstPairing_elt, fstPairing_elt, coevTwistEquiv_lact,
      Algebra.TensorProduct.comm_tmul, cuspPairing_balance]
  snd_lact b m n := by
    obtain ⟨b, rfl⟩ := (opLin A).surjective b
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.lact_homElt, sndPairing_elt, sndPairing_elt, evTwistEquiv_ract,
      Algebra.TensorProduct.comm_tmul, cuspPairing_ract, opLin_mul]
  snd_ract m n b := by
    obtain ⟨b, rfl⟩ := (opLin A).surjective b
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.ract_invElt, sndPairing_elt, sndPairing_elt, cuspPairing_lact, opLin_mul]
  snd_balance m a n := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    rw [r.ract_homElt, r.lact_invElt, sndPairing_elt, sndPairing_elt, evTwistEquiv_ract,
      Algebra.TensorProduct.comm_tmul, cuspPairing_balance]
  assoc m n m' := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    obtain ⟨m', rfl⟩ := r.homElt.surjective m'
    rw [sndPairing_elt, fstPairing_elt, r.lact_homElt, r.ract_homElt]
    refine congrArg r.homElt ?_
    have h := cuspPairing_assoc_ev c.cusp c.evTwist c.coevTwist c.swallowtailEv m' m
      (c.flipInvMap n)
    rwa [c.flipInvMap_flipInvMap] at h
  assoc' n m n' := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    obtain ⟨n', rfl⟩ := r.invElt.surjective n'
    rw [sndPairing_elt, fstPairing_elt, r.lact_invElt, r.ract_invElt]
    refine congrArg r.invElt ?_
    have h := cuspPairing_assoc_coev c.cusp c.evTwist c.coevTwist c.swallowtail (c.flipMap m)
      n' n
    rwa [c.flipMap_flipMap] at h
  exists_fst_eq_one := by
    obtain ⟨z, hz⟩ := exists_lift_cuspPairing c.cusp (1 : A)
    refine ⟨TensorProduct.congr ((c.flipInvMap).symm ≪≫ₗ r.invElt) r.homElt z, ?_⟩
    refine Eq.trans ?_ hz
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n m =>
      rw [TensorProduct.congr_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact (c.fstPairing_elt r _ m).trans
        (congrArg (fun x => cuspPairing c.cusp x m) (c.flipInvMap.apply_symm_apply n))
    | add z w hz hw => simp only [map_add, hz, hw]
  exists_snd_eq_one := by
    obtain ⟨z, hz⟩ := exists_lift_cuspPairing c.cusp (1 : A)
    refine ⟨TensorProduct.comm k _ _
      (TensorProduct.congr r.invElt (c.flipMap.symm ≪≫ₗ r.homElt) z), ?_⟩
    refine Eq.trans ?_ (congrArg (opLin A) hz)
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n m =>
      rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul]
      exact (c.sndPairing_elt r _ n).trans
        (congrArg (fun x => opLin A (cuspPairing c.cusp n x)) (c.flipMap.apply_symm_apply m))
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The Morita context between the algebra and its opposite. -/
noncomputable def context : A ≌ opp A := (c.surjectivePairing r).context

lemma unitPairing_context_elt (n : space N) (m : space M) :
    unitPairing (c.context r) (r.invElt n) (r.homElt m) =
      cuspPairing c.cusp (c.flipInvMap n) m :=
  ((c.surjectivePairing r).unitPairing_context _ _).trans (c.fstPairing_elt r n m)

lemma counitPairing_context_elt (m : space M) (n : space N) :
    counitPairing (c.context r) (r.homElt m) (r.invElt n) =
      opLin A (cuspPairing c.cusp n (c.flipMap m)) :=
  ((c.surjectivePairing r).counitPairing_context _ _).trans (c.sndPairing_elt r m n)

/-- The twist of the evaluation as a linear map to the conjugate bimodule. -/
noncomputable def swapHomEquiv :
    space (c.context r).hom ≃ₗ[k] space (conjContext (c.context r)).hom :=
  (show space (c.context r).hom ≃ₗ[k] space M from r.homElt.symm) ≪≫ₗ c.flipMap ≪≫ₗ
    (show space M ≃ₗ[k] space (c.context r).hom from r.homElt) ≪≫ₗ toConj (c.context r)

lemma swapHomEquiv_elt (m : space M) :
    c.swapHomEquiv r (r.homElt m) = toConj (c.context r) (r.homElt (c.flipMap m)) := by
  show toConj (c.context r) (r.homElt (c.flipMap (r.homElt.symm (r.homElt m)))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The twist of the coevaluation as a linear map to the conjugate bimodule. -/
noncomputable def swapInvEquiv :
    space (c.context r).inv ≃ₗ[k] space (conjContext (c.context r)).inv :=
  (show space (c.context r).inv ≃ₗ[k] space N from r.invElt.symm) ≪≫ₗ c.flipInvMap ≪≫ₗ
    (show space N ≃ₗ[k] space (c.context r).inv from r.invElt) ≪≫ₗ toConjInv (c.context r)

lemma swapInvEquiv_elt (n : space N) :
    c.swapInvEquiv r (r.invElt n) = toConjInv (c.context r) (r.invElt (c.flipInvMap n)) := by
  show toConjInv (c.context r) (r.invElt (c.flipInvMap (r.invElt.symm (r.invElt n)))) = _
  rw [LinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The twists as an isomorphism of the context with its conjugate. -/
noncomputable def swap : EquivalenceIso (c.context r) (conjContext (c.context r)) :=
  equivalenceIsoOfPairing
    (isoMk (c.swapHomEquiv r)
      (fun b m => by
        obtain ⟨b, rfl⟩ := (opLin A).surjective b
        obtain ⟨m, rfl⟩ := r.homElt.surjective m
        rw [swapHomEquiv_elt, lact_toConj, LinearEquiv.symm_apply_apply]
        refine (congrArg (c.swapHomEquiv r) (r.lact_homElt b m)).trans ?_
        rw [swapHomEquiv_elt, evTwistEquiv_ract, Algebra.TensorProduct.comm_tmul]
        exact congrArg (toConj (c.context r)) (r.ract_homElt _ b).symm)
      (fun m a => by
        obtain ⟨m, rfl⟩ := r.homElt.surjective m
        rw [swapHomEquiv_elt, ract_toConj]
        refine (congrArg (c.swapHomEquiv r) (r.ract_homElt m a)).trans ?_
        rw [swapHomEquiv_elt, evTwistEquiv_ract, Algebra.TensorProduct.comm_tmul]
        exact congrArg (toConj (c.context r)) (r.lact_homElt a _).symm))
    (isoMk (c.swapInvEquiv r)
      (fun a n => by
        obtain ⟨n, rfl⟩ := r.invElt.surjective n
        rw [swapInvEquiv_elt, lact_toConjInv]
        refine (congrArg (c.swapInvEquiv r) (r.lact_invElt a n)).trans ?_
        rw [swapInvEquiv_elt, coevTwistEquiv_lact, Algebra.TensorProduct.comm_tmul]
        exact congrArg (toConjInv (c.context r)) (r.ract_invElt _ a).symm)
      (fun n b => by
        obtain ⟨b, rfl⟩ := (opLin A).surjective b
        obtain ⟨n, rfl⟩ := r.invElt.surjective n
        rw [swapInvEquiv_elt, ract_toConjInv, LinearEquiv.symm_apply_apply]
        refine (congrArg (c.swapInvEquiv r) (r.ract_invElt n b)).trans ?_
        rw [swapInvEquiv_elt, coevTwistEquiv_lact, Algebra.TensorProduct.comm_tmul]
        exact congrArg (toConjInv (c.context r)) (r.lact_invElt b _).symm))
    fun m n => by
      obtain ⟨m, rfl⟩ := r.homElt.surjective m
      obtain ⟨n, rfl⟩ := r.invElt.surjective n
      refine (congrArg₂ (fun x y => counitPairing (conjContext (c.context r)) x y)
        (c.swapHomEquiv_elt r m) (c.swapInvEquiv_elt r n)).trans ?_
      rw [counitPairing_toConj, unitPairing_context_elt, flipInvMap_flipInvMap,
        counitPairing_context_elt]

set_option backward.isDefEq.respectTransparency false in
/-- The stellar structure of a cusp and twists. -/
noncomputable def stellar : StellarStructure A where
  context := c.context r
  swap := c.swap r
  swap_swap m := by
    obtain ⟨m, rfl⟩ := r.homElt.surjective m
    show (toConj (c.context r)).symm (c.swapHomEquiv r ((toConj (c.context r)).symm
      (c.swapHomEquiv r (r.homElt m)))) = _
    rw [swapHomEquiv_elt, LinearEquiv.symm_apply_apply, swapHomEquiv_elt,
      LinearEquiv.symm_apply_apply, flipMap_flipMap]
  swap_swap_inv n := by
    obtain ⟨n, rfl⟩ := r.invElt.surjective n
    show (toConjInv (c.context r)).symm (c.swapInvEquiv r ((toConjInv (c.context r)).symm
      (c.swapInvEquiv r (r.invElt n)))) = _
    rw [swapInvEquiv_elt, LinearEquiv.symm_apply_apply, swapInvEquiv_elt,
      LinearEquiv.symm_apply_apply, flipInvMap_flipInvMap]

lemma flip_stellar (m : space M) :
    (c.stellar r).flip (r.homElt m) = r.homElt (c.flipMap m) :=
  (congrArg (toConj (c.context r)).symm (c.swapHomEquiv_elt r m)).trans
    (LinearEquiv.symm_apply_apply _ _)

lemma flipInv_stellar (n : space N) :
    (c.stellar r).flipInv (r.invElt n) = r.invElt (c.flipInvMap n) :=
  (congrArg (toConjInv (c.context r)).symm (c.swapInvEquiv_elt r n)).trans
    (LinearEquiv.symm_apply_apply _ _)

end ElbowCusp

end Canon.Alg2
