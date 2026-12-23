import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.CuspReflected
import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# The swallowtails of a stellar algebra

The birth of a zigzag followed by the death of the reflected one is the identity of either elbow.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)
  (d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context) (coevMor S.context))

/-- The names of a pair of elements in the first zigzag. -/
abbrev cuspName (m : space S.context.hom) (n : space S.context.inv) :
    Gen.carrier (zigzagFst (evMor S.context) (coevMor S.context)) :=
  ((((⟨⟩, (m, ⟨⟩)), ⟨⟩), (⟨⟩, n)), ⟨⟩)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
/-- The exchange in a swallowtail passes the outer coevaluation into the zigzag. -/
lemma app_zigzagCoevIso (m : space S.context.hom) (n n' : space S.context.inv) :
    app (zigzagCoevIso (evMor S.context) (coevMor S.context)).hom
        (cmk (coevMor S.context)
          (tensorHom (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)))
          (tmk (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)) (1 : A) (S.cuspElt m n))
          (coevElt S.context n')) =
      cmk (coevMor S.context)
        (tensorHom (zigzagSnd (evMor S.context) (coevMor S.context)) (𝟙 A))
        (tmk (zigzagSnd (evMor S.context) (coevMor S.context)) (𝟙 A) (S.reflectedElt m n')
          (1 : A))
        (coevElt S.context n) :=
  GenIso.app_gen (e := zigzagCoevIso (evMor S.context) (coevMor S.context))
    ((⟨⟩, S.cuspName m n), n')

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
/-- The exchange in a swallowtail passes the outer evaluation into the zigzag. -/
lemma app_zigzagEvIso (m m' : space S.context.hom) (n : space S.context.inv) :
    app (zigzagEvIso (evMor S.context) (coevMor S.context)).hom
        (cmk (tensorHom (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A))
          (evMor S.context) (evElt S.context m')
          (tmk (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A) (S.cuspElt m n)
            (1 : A))) =
      cmk (tensorHom (𝟙 A) (zigzagSnd (evMor S.context) (coevMor S.context)))
        (evMor S.context) (evElt S.context m)
        (tmk (𝟙 A) (zigzagSnd (evMor S.context) (coevMor S.context)) (1 : A)
          (S.reflectedElt m' n)) :=
  GenIso.app_gen (e := zigzagEvIso (evMor S.context) (coevMor S.context))
    (m', (S.cuspName m n, ⟨⟩))

set_option backward.isDefEq.respectTransparency false in
/-- A zigzag born beside a strand on the left. -/
lemma app_birth (a : A) :
    app ((tensorId A A).inv ≫ tensorHom₂ (𝟙 (𝟙 A)) S.cuspIso.inv)
        ((1 : A) ⊗ₜ[k] a : tensorAlg A A) =
      tmk (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)) (1 : A)
        (S.cuspInvMap (app S.context.unit.hom a)) :=
  (app_tensorMap_tmk (𝟙 (𝟙 A)) S.cuspIso.inv (1 : A) a).trans
    (congrArg (tmk (𝟙 A) _ (1 : A)) (S.app_cuspIso_inv a))

set_option backward.isDefEq.respectTransparency false in
/-- The death of the reflected zigzag beside a strand on the right. -/
lemma app_death (m : space S.context.hom) (n : space S.context.inv) :
    app (tensorHom₂ S.cuspReflIso.hom (𝟙 (𝟙 A)) ≫ (tensorId A A).hom)
        (tmk (zigzagSnd (evMor S.context) (coevMor S.context)) (𝟙 A) (S.reflectedElt m n)
          (1 : A)) =
      (unitPairing S.context n (S.flip m) ⊗ₜ[k] (1 : A) : tensorAlg A A) := by
  rw [app_comp]
  exact (congrArg (app (tensorId A A).hom)
    (app_tensorMap_tmk S.cuspReflIso.hom (𝟙 (𝟙 A)) _ _)).trans
      (congrArg (fun w => app (tensorId A A).hom (tmk (𝟙 A) (𝟙 A) w (1 : A)))
        (S.app_cuspReflIso_hom m n))

set_option backward.isDefEq.respectTransparency false in
/-- A zigzag born on the left carries an outer coevaluation to a flipped one. -/
lemma app_swallowtail_cmk (m : space S.context.hom) (n n₀ : space S.context.inv) :
    app ((zigzagCoevIso (evMor S.context) (coevMor S.context)).hom ≫
        coevMor S.context ◁ (tensorHom₂ S.cuspReflIso.hom (𝟙 (𝟙 A)) ≫ (tensorId A A).hom) ≫
          (ρ_ (coevMor S.context)).hom)
        (cmk (coevMor S.context)
          (tensorHom (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)))
          (tmk (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)) (1 : A) (S.cuspElt m n))
          (coevElt S.context n₀)) =
      lact (coevMor S.context) (unitPairing S.context n₀ (S.flip m) ⊗ₜ[k] (1 : A))
        (coevElt S.context n) := by
  rw [app_comp, app_comp, app_zigzagCoevIso, app_whiskerLeft_cmk, app_death]
  exact app_rightUnitor_hom_cmk _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of a swallowtail after the birth of the zigzag, on any element representing the
born pair. -/
lemma app_swallowtail_birth (q : space (S.context.hom ≫ S.context.inv))
    (n₀ : space S.context.inv) :
    app ((zigzagCoevIso (evMor S.context) (coevMor S.context)).hom ≫
        coevMor S.context ◁ (tensorHom₂ S.cuspReflIso.hom (𝟙 (𝟙 A)) ≫ (tensorId A A).hom) ≫
          (ρ_ (coevMor S.context)).hom)
        (cmk (coevMor S.context)
          (tensorHom (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)))
          (tmk (𝟙 A) (zigzagFst (evMor S.context) (coevMor S.context)) (1 : A) (S.cuspInvMap q))
          (coevElt S.context n₀)) =
      coevElt S.context (ract S.context.inv n₀ (opLin A (app S.context.unit.inv q))) := by
  induction q using cmk_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul n m =>
    rw [cuspInvMap_cmk, app_swallowtail_cmk, lact_coevElt]
    refine congrArg (coevElt S.context) ?_
    rw [show opLin A (1 : A) = 1 from rfl, ract_one, pairing_assoc', counitPairing_eq,
      flip_flip, flipInv_flipInv]
    rfl

/-- The swallowtail on the coevaluation is the identity. -/
lemma swallowtail_eq (hfst : d.cuspFst.inv = S.cuspIso.inv)
    (hsnd : d.cuspSnd.hom = S.cuspReflIso.hom) : d.swallowtail = 𝟙 (coevMor S.context) := by
  refine Eq.trans (b := (ρ_ (coevMor S.context)).inv ≫
    coevMor S.context ◁ ((tensorId A A).inv ≫ tensorHom₂ (𝟙 (𝟙 A)) S.cuspIso.inv) ≫
      ((zigzagCoevIso (evMor S.context) (coevMor S.context)).hom ≫
        coevMor S.context ◁ (tensorHom₂ S.cuspReflIso.hom (𝟙 (𝟙 A)) ≫ (tensorId A A).hom) ≫
          (ρ_ (coevMor S.context)).hom)) ?_ ?_
  · rw [← hfst, ← hsnd]
  refine hom₂_ext fun x => ?_
  obtain ⟨n₀, rfl⟩ := (coevElt S.context).surjective x
  rw [app_id, app_comp, app_rightUnitor_inv, app_comp]
  refine (congrArg (app _) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
  refine (congrArg (fun w => app _ (cmk _ _ w _)) (S.app_birth 1)).trans ?_
  rw [app_swallowtail_birth]
  exact congrArg (coevElt S.context)
    ((congrArg (fun a => ract S.context.inv n₀ (opLin A a))
      (app_inv_app_hom S.context.unit (1 : A))).trans (ract_one S.context.inv n₀))

set_option backward.isDefEq.respectTransparency false in
/-- A zigzag born beside a strand on the right. -/
lemma app_birthEv (a : A) :
    app ((tensorId A A).inv ≫ tensorHom₂ S.cuspIso.inv (𝟙 (𝟙 A)))
        (a ⊗ₜ[k] (1 : A) : tensorAlg A A) =
      tmk (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A)
        (S.cuspInvMap (app S.context.unit.hom a)) (1 : A) :=
  (app_tensorMap_tmk S.cuspIso.inv (𝟙 (𝟙 A)) a (1 : A)).trans
    (congrArg (fun w => tmk _ (𝟙 A) w (1 : A)) (S.app_cuspIso_inv a))

set_option backward.isDefEq.respectTransparency false in
/-- The death of the reflected zigzag beside a strand on the left. -/
lemma app_deathEv (m : space S.context.hom) (n : space S.context.inv) :
    app (tensorHom₂ (𝟙 (𝟙 A)) S.cuspReflIso.hom ≫ (tensorId A A).hom)
        (tmk (𝟙 A) (zigzagSnd (evMor S.context) (coevMor S.context)) (1 : A)
          (S.reflectedElt m n)) =
      ((1 : A) ⊗ₜ[k] unitPairing S.context n (S.flip m) : tensorAlg A A) := by
  rw [app_comp]
  exact (congrArg (app (tensorId A A).hom)
    (app_tensorMap_tmk (𝟙 (𝟙 A)) S.cuspReflIso.hom _ _)).trans
      (congrArg (fun w => app (tensorId A A).hom (tmk (𝟙 A) (𝟙 A) (1 : A) w))
        (S.app_cuspReflIso_hom m n))

set_option backward.isDefEq.respectTransparency false in
/-- A zigzag born on the left of an evaluation carries it to the born element of the context. -/
lemma app_swallowtailEv_cmk (m m₀ : space S.context.hom) (n : space S.context.inv) :
    app ((zigzagEvIso (evMor S.context) (coevMor S.context)).hom ≫
        (tensorHom₂ (𝟙 (𝟙 A)) S.cuspReflIso.hom ≫ (tensorId A A).hom) ▷ evMor S.context ≫
          (λ_ (evMor S.context)).hom)
        (cmk (tensorHom (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A))
          (evMor S.context) (evElt S.context m₀)
          (tmk (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A) (S.cuspElt m n)
            (1 : A))) =
      ract (evMor S.context) (evElt S.context m)
        ((1 : A) ⊗ₜ[k] unitPairing S.context n (S.flip m₀)) := by
  rw [app_comp, app_comp, app_zigzagEvIso, app_whiskerRight_cmk, app_deathEv]
  exact app_leftUnitor_hom_cmk _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The value of a swallowtail on an evaluation after the birth of the zigzag, on any element
representing the born pair. -/
lemma app_swallowtailEv_birth (q : space (S.context.hom ≫ S.context.inv))
    (m₀ : space S.context.hom) :
    app ((zigzagEvIso (evMor S.context) (coevMor S.context)).hom ≫
        (tensorHom₂ (𝟙 (𝟙 A)) S.cuspReflIso.hom ≫ (tensorId A A).hom) ▷ evMor S.context ≫
          (λ_ (evMor S.context)).hom)
        (cmk (tensorHom (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A))
          (evMor S.context) (evElt S.context m₀)
          (tmk (zigzagFst (evMor S.context) (coevMor S.context)) (𝟙 A) (S.cuspInvMap q)
            (1 : A))) =
      evElt S.context (ract S.context.hom m₀ (app S.context.unit.inv q)) := by
  induction q using cmk_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul n m =>
    rw [cuspInvMap_cmk, app_swallowtailEv_cmk, ract_evElt]
    refine congrArg (evElt S.context) ?_
    rw [ract_one, ← counitPairing_eq, pairing_assoc]
    rfl

/-- The swallowtail on the evaluation is the identity. -/
lemma swallowtailEv_eq (hfst : d.cuspFst.inv = S.cuspIso.inv)
    (hsnd : d.cuspSnd.hom = S.cuspReflIso.hom) : d.swallowtailEv = 𝟙 (evMor S.context) := by
  refine Eq.trans (b := (λ_ (evMor S.context)).inv ≫
    ((tensorId A A).inv ≫ tensorHom₂ S.cuspIso.inv (𝟙 (𝟙 A))) ▷ evMor S.context ≫
      ((zigzagEvIso (evMor S.context) (coevMor S.context)).hom ≫
        (tensorHom₂ (𝟙 (𝟙 A)) S.cuspReflIso.hom ≫ (tensorId A A).hom) ▷ evMor S.context ≫
          (λ_ (evMor S.context)).hom)) ?_ ?_
  · rw [← hfst, ← hsnd]
  refine hom₂_ext fun x => ?_
  obtain ⟨m₀, rfl⟩ := (evElt S.context).surjective x
  rw [app_id, app_comp, app_leftUnitor_inv, app_comp]
  refine (congrArg (app _) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
  refine (congrArg (fun w => app _ (cmk _ _ _ w)) (S.app_birthEv 1)).trans ?_
  rw [app_swallowtailEv_birth]
  exact congrArg (evElt S.context)
    ((congrArg (ract S.context.hom m₀) (app_inv_app_hom S.context.unit (1 : A))).trans
      (ract_one S.context.hom m₀))

end Canon.StellarStructure
