import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.ChangeHom
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.PulledModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Model
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Cells
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Frobenius

/-!
# Every unoriented theory in the Morita bicategory comes from a stellar Frobenius algebra

The value at the point of a model of the presentation of unoriented 2-dimensional bordisms is a
stellar separable symmetric Frobenius algebra, and evaluation in the model is equivalent to
evaluation in the model of that algebra.

## Main results

* `Bord2.Unoriented.exists_stellarFrobenius_areEquivalentObjects`: homomorphisms out of the
  presented bicategory are equivalent to those of stellar Frobenius algebras.
-/

universe u

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory Alg2 SymmetricMonoidalComputad SymmetricMonoidalPresentation
  SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k]

section Reading

variable {A : Alg2 k} {M : tensorObj A A ⟶ (unit : Alg2 k)}
  {N : (unit : Alg2 k) ⟶ tensorObj A A} (c : ElbowCusp M N) (r : ElbowReading M N)

set_option backward.isDefEq.respectTransparency false in
/-- The elbow is that of the context read from it. -/
noncomputable def evReadingIso : M ≅ evMor (c.context r) :=
  isoMk (r.homElt ≪≫ₗ evElt (c.context r))
    (fun z m => by
      show evElt (c.context r) (r.homElt (lact M z m)) =
        lact (evMor (c.context r)) z (evElt (c.context r) (r.homElt m))
      refine ((congrArg (fun x => evElt (c.context r) (r.homElt x))
        (lact_unitAlg M z m)).trans ?_).trans (lact_evElt _ z _).symm
      exact congrArg (evElt (c.context r)) (map_smul r.homElt (show k from z) m))
    (fun m p => by
      show evElt (c.context r) (r.homElt (ract M m p)) =
        ract (evMor (c.context r)) (evElt (c.context r) (r.homElt m)) p
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul a b =>
        rw [ract_evElt]
        refine congrArg (evElt (c.context r)) ?_
        exact (congrArg r.homElt ((ract_ract_tmul M m a 1 1 b).trans
          (by rw [mul_one, one_mul])).symm).trans
            ((r.lact_homElt b _).symm.trans (congrArg (lact r.hom (opLin A b))
              (r.ract_homElt m a).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- The turned elbow is that of the context read from it. -/
noncomputable def coevReadingIso : N ≅ coevMor (c.context r) :=
  isoMk (r.invElt ≪≫ₗ coevElt (c.context r))
    (fun p n => by
      show coevElt (c.context r) (r.invElt (lact N p n)) =
        lact (coevMor (c.context r)) p (coevElt (c.context r) (r.invElt n))
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | tmul a b =>
        rw [lact_coevElt]
        refine congrArg (coevElt (c.context r)) ?_
        exact (congrArg r.invElt ((lact_lact_tmul N n a 1 1 b).trans
          (by rw [mul_one, one_mul])).symm).trans
            ((r.lact_invElt a _).symm.trans (congrArg (lact r.inv a)
              (r.ract_invElt n b).symm)))
    (fun n z => by
      show coevElt (c.context r) (r.invElt (ract N n z)) =
        ract (coevMor (c.context r)) (coevElt (c.context r) (r.invElt n)) z
      refine ((congrArg (fun x => coevElt (c.context r) (r.invElt x))
        (ract_unitAlg N n z)).trans ?_).trans (ract_coevElt _ _ z).symm
      exact congrArg (coevElt (c.context r)) (map_smul r.invElt (show k from z) n))

end Reading

/-- The elbows of a context read in the bimodules of the context. -/
noncomputable def contextReading {A : Alg2 k} (s : A ≌ opp A) :
    ElbowReading (evMor s) (coevMor s) where
  hom := s.hom
  inv := s.inv
  homElt := (evElt s).symm
  invElt := (coevElt s).symm
  lact_homElt a m := by
    obtain ⟨m, rfl⟩ := (evElt s).surjective m
    rw [ract_evElt, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg (lact s.hom (opLin A a)) (ract_one s.hom m).symm
  ract_homElt m a := by
    obtain ⟨m, rfl⟩ := (evElt s).surjective m
    rw [ract_evElt, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (lact_one s.hom _).symm
  lact_invElt a n := by
    obtain ⟨n, rfl⟩ := (coevElt s).surjective n
    rw [lact_coevElt, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg (lact s.inv a) (ract_one s.inv n).symm
  ract_invElt n a := by
    obtain ⟨n, rfl⟩ := (coevElt s).surjective n
    rw [lact_coevElt, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (lact_one s.inv _).symm

/-- Interpretations with the same values at objects are equal if their values at the generating
1-morphisms and 2-morphisms are. -/
lemma interpretation_ext {A : Alg2 k} {K K' : computad.Interpretation (Alg2 k)}
    (hK : K.obj = fun _ => A) (hK' : K'.obj = fun _ => A)
    (h : ∀ {x y : Word Unit} (f : Elbow x y), HEq (K.hom f) (K'.hom f))
    (h₂ : ∀ {x y : Word Unit} {f g : Sentence Elbow x y} (η : Cell f g),
      HEq (K.hom₂ η) (K'.hom₂ η)) : K = K' := by
  obtain ⟨o, e, e₂⟩ := K
  obtain ⟨o', e', e₂'⟩ := K'
  cases hK
  cases hK'
  obtain rfl : @e = @e' := funext fun x => funext fun y => funext fun f => eq_of_heq (h f)
  obtain rfl : @e₂ = @e₂' :=
    funext fun x => funext fun y => funext fun f => funext fun g => funext fun η =>
      eq_of_heq (h₂ η)
  rfl

variable {A : Alg2 k} (S : StellarStructure A)

/-- The names of elements of the zigzag are pairs. -/
lemma cusp_ext {φ ψ : zigzagFst (evMor S.context) (coevMor S.context) ⟶ 𝟙 A}
    (h : ∀ m n, app φ (S.cuspElt m n) = app ψ (S.cuspElt m n)) : φ = ψ :=
  hom₂_ext_gen fun t => by
    obtain ⟨⟨⟨⟨⟨⟩, m, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩, n⟩, ⟨⟩⟩ := t
    exact h m n

section Stellar

variable {s : A ≌ opp A} (c : ElbowCusp (evMor s) (coevMor s))

/-- The stellar structure of a cusp on the elbows of a context. -/
noncomputable abbrev stellarOf : StellarStructure A := c.stellar (contextReading s)

set_option backward.isDefEq.respectTransparency false in
/-- The cusp is that of the stellar structure. -/
lemma cusp_hom_eq : c.cusp.hom = (stellarOf c).cuspIso.hom := by
  refine cusp_ext (stellarOf c) fun m n => ?_
  rw [StellarStructure.app_cuspIso_hom_cuspElt]
  refine Eq.trans (b := cuspPairing c.cusp (coevElt s n) (evElt s m)) rfl ?_
  refine Eq.symm ?_
  refine (congrArg (fun x => unitPairing (stellarOf c).context x m)
    (c.flipInv_stellar (contextReading s) (coevElt s n))).trans ?_
  refine (c.unitPairing_context_elt (contextReading s) (c.flipInvMap (coevElt s n))
    (evElt s m)).trans ?_
  rw [c.flipInvMap_flipInvMap]

set_option backward.isDefEq.respectTransparency false in
/-- The twist of the evaluation is that of the stellar structure. -/
lemma evTwist_hom_eq : c.evTwist.hom = (stellarOf c).evTwistIso.hom := by
  refine hom₂_ext fun x => ?_
  obtain ⟨m, rfl⟩ := (evElt s).surjective x
  refine (app_evTwist c.evTwist _).trans ?_
  refine Eq.symm (((stellarOf c).app_evTwistIso m).trans ?_)
  exact congrArg (fun y => cmk (braiding A A) (evMor s) (evElt s y) _)
    (c.flip_stellar (contextReading s) (evElt s m))

set_option backward.isDefEq.respectTransparency false in
/-- The twist of the coevaluation is that of the stellar structure. -/
lemma coevTwist_hom_eq : c.coevTwist.hom = (stellarOf c).coevTwistIso.hom := by
  refine hom₂_ext fun x => ?_
  obtain ⟨n, rfl⟩ := (coevElt s).surjective x
  refine (app_coevTwist c.coevTwist _).trans ?_
  refine Eq.symm (((stellarOf c).app_coevTwistIso n).trans ?_)
  exact congrArg (fun y => cmk (coevMor s) (braiding A A) _ (coevElt s y))
    (c.flipInv_stellar (contextReading s) (coevElt s n))

end Stellar

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
-- The values of all generators and relations are compared.
/-- A model with the elbows of a context as values at the 1-morphisms is the model of a stellar
separable symmetric Frobenius algebra. -/
theorem exists_stellarFrobenius_model_eq {A : Alg2 k} (s : A ≌ opp A)
    (J : Unoriented.presentation.Model (Alg2 k)) (hobj : J.obj = fun _ => A)
    (hhom : ∀ {x y : Word Unit} (f : Elbow x y), HEq (J.hom f) (elbowBimodule s f)) :
    ∃ X : StellarFrobenius k, X.model = J := by
  obtain ⟨⟨o, e, e₂⟩, hrel⟩ := J
  cases hobj
  obtain rfl : @e = fun {x y} f => elbowBimodule s f :=
    funext fun x => funext fun y => funext fun f => eq_of_heq (hhom f)
  let J : Unoriented.presentation.Model (Alg2 k) :=
    ⟨⟨fun _ => A, fun {x y} f => elbowBimodule s f, e₂⟩, hrel⟩
  let c : ElbowCusp (evMor s) (coevMor s) := elbowCusp J
  let S := stellarOf c
  let d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
      (coevMor S.context) := cellsOf J.toInterpretation
  have hC : cuspOf J = S.cuspIso := Iso.ext (cusp_hom_eq c)
  have hE : evTwistOf J = S.evTwistIso := Iso.ext (evTwist_hom_eq c)
  have hE' : coevTwistOf J = S.coevTwistIso := Iso.ext (coevTwist_hom_eq c)
  have hrefl : d.cuspFst'.inv = S.cuspReflIso.inv := by
    refine (reflectedOf_inv_eq J).trans ?_
    rw [hC, hE, hE']
    rfl
  have hcap : coevMor S.context ◁ S.evTwistIso.inv ≫ d.cap =
      (α_ (coevMor S.context) (braiding A A) (evMor S.context)).inv ≫
        S.coevTwistIso.inv ▷ evMor S.context ≫ d.cap := by
    rw [← hE, ← hE']
    exact evalCell_eq_of_relation J .symmetryCap
  obtain ⟨F, hF, hsep, hcompat, hc, hsh, hsi, hcup⟩ := S.exists_stellarFrobenius d hcap
    (evalCell_eq_of_relation J (.morse .saddleCap))
    (evalCell_eq_of_relation J (.morse .saddleCapEv))
    (evalCell_eq_of_relation J (.morse .cupSaddleEv)) rfl (congrArg Iso.hom hC) hrefl
    ((eval_flipCuspSaddle J.toInterpretation).symm.trans
      ((evalCell_eq_of_relation J (.cuspFlip .flip)).trans
        (eval_flipSaddleCusp J.toInterpretation)))
  let X : StellarFrobenius k := ⟨A, F, hF, hsep, S, hcompat⟩
  refine ⟨X, ?_⟩
  have hK : X.interpretation = J.toInterpretation := by
    refine interpretation_ext (A := A) rfl rfl (fun f => ?_) fun η => ?_
    · cases f <;> rfl
    · cases η with
      | cup => exact heq_of_eq (hcup X.window X.exists_window.choose_spec.2).symm
      | cap => exact heq_of_eq hc.symm
      | saddle => exact heq_of_eq hsh.symm
      | saddle' => exact heq_of_eq hsi.symm
      | cuspDeath => exact heq_of_eq (congrArg Iso.hom hC).symm
      | cuspBirth => exact heq_of_eq (congrArg Iso.inv hC).symm
      | evUntwist => exact heq_of_eq (congrArg Iso.inv hE).symm
      | evTwist => exact heq_of_eq (congrArg Iso.hom hE).symm
      | coevUntwist => exact heq_of_eq (congrArg Iso.inv hE').symm
      | coevTwist => exact heq_of_eq (congrArg Iso.hom hE').symm
  have key : ∀ {K K' : Unoriented.presentation.Model (Alg2 k)},
      K.toInterpretation = K'.toInterpretation → K = K' := by
    rintro ⟨K, _⟩ ⟨K', _⟩ h
    cases h
    rfl
  exact key (K := X.model) (K' := J) hK

set_option maxHeartbeats 2000000 in
-- The new values at the elbows are compared with the old ones at each generator.
/-- Every evaluation is equivalent to that of a stellar separable symmetric Frobenius algebra. -/
theorem exists_stellarFrobenius_areEquivalentObjects_eval
    (I : Unoriented.presentation.Model (Alg2 k)) :
    ∃ X : StellarFrobenius k, AreEquivalentObjects (evalHomomorphism I)
      (evalHomomorphism X.model) := by
  let c := elbowCusp I
  let r := unbentReading (I.hom Elbow.ev) (I.hom Elbow.coev)
  let ι : ∀ {x y : Word Unit} (f : Elbow x y), I.hom f ≅ elbowBimodule (c.context r) f :=
    fun f => match f with
      | .ev => evReadingIso c r
      | .coev => coevReadingIso c r
  obtain ⟨X, hX⟩ := exists_stellarFrobenius_model_eq (c.context r)
    (changeHomModel I (fun {x y} f => elbowBimodule (c.context r) f) @ι) rfl fun f => HEq.rfl
  exact ⟨X, hX ▸ areEquivalentObjects_changeHomModel I _ @ι⟩

/-- Every homomorphism out of the presented bicategory is equivalent to evaluation in the model of
a stellar separable symmetric Frobenius algebra. -/
theorem exists_stellarFrobenius_areEquivalentObjects
    (W : SymmetricMonoidalHomomorphism Unoriented.presentation.Free (Alg2 k)) :
    ∃ X : StellarFrobenius k, AreEquivalentObjects (evalHomomorphism X.model) W := by
  obtain ⟨I, φ, ψ, ⟨u⟩, ⟨v⟩⟩ := exists_model_areEquivalentObjects W
  obtain ⟨X, φ', ψ', ⟨u'⟩, ⟨v'⟩⟩ := exists_stellarFrobenius_areEquivalentObjects_eval I
  refine ⟨X, ψ' ≫ ψ, φ ≫ φ', ?_⟩
  exact ⟨⟨((WeakInverse.mk v'.symm u'.symm).comp (WeakInverse.mk v.symm u.symm)).unit⟩,
    ⟨((WeakInverse.mk v'.symm u'.symm).comp (WeakInverse.mk v.symm u.symm)).counit⟩⟩

end Canon.Bord2.Unoriented
