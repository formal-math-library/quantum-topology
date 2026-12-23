import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.TautologicalMorphism
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomTransformation

/-!
# A morphism of stellar algebras from squares at the elbows

Let `e` be a Morita context and let squares on `e ⊗ e` at the two elbows commute with the deaths
of a circle and of a zigzag and with the two twists. Compared with the squares of the tautological
morphism to the transferred structure, they give isomorphisms between the bimodules of the
transferred context and of the target which form a morphism of stellar algebras compatible with the
traces.
-/

universe u

namespace Canon

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

namespace BicatSquare

variable {C : Type*} [Bicategory C] {a a' c : C}

/-- A square with an identity as last side agrees with a second one along any comparison whose
whiskering is the composite of the two. -/
lemma isCompatible_comparisonLeft {u : a ⟶ c} {v v' : a' ⟶ c} {f : a ⟶ a'} (i : f ≫ v ≅ u)
    (τ : BicatSquare u v' f (𝟙 c)) (K : v ≅ v')
    (h : f ◁ K.inv = ((τ ≪≫ ρ_ u) ≪≫ i.symm).hom) :
    IsCompatible (i ≪≫ (ρ_ u).symm) τ (Iso.refl _) K := by
  have h' : f ◁ K.hom = i.hom ≫ (ρ_ u).inv ≫ τ.inv := by
    have := congrArg Iso.inv
      (Iso.ext (α := whiskerLeftIso f K.symm) (β := (τ ≪≫ ρ_ u) ≪≫ i.symm) h)
    simpa using this
  simp [IsCompatible, h']

/-- A square with an identity as first side agrees with a second one along the comparison made of
the two. -/
lemma isCompatible_comparisonRight {u : c ⟶ a} {v v' : c ⟶ a'} {g : a ⟶ a'} (j : v ≅ u ≫ g)
    (τ : BicatSquare u v' (𝟙 c) g) :
    IsCompatible (λ_ v ≪≫ j) τ (Iso.refl _) (j ≪≫ ((λ_ v').symm ≪≫ τ).symm) := by
  simp [IsCompatible]

/-- If squares are compatible along comparisons that are the identity on their first sides, and
each pair commutes with the same 2-cell between those sides, the comparisons commute with the
2-cells between the second sides. -/
lemma natural_comparison {b b' : C} {u u₂ : a ⟶ b} {v w v' w' : a' ⟶ b'} {f : a ⟶ a'} {f' : a' ⟶ a}
    (ι : f' ≫ f ≅ 𝟙 a') {g : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u₂ w f g}
    {s' : BicatSquare u v' f g} {t' : BicatSquare u₂ w' f g} {P : u ≅ u} {P₂ : u₂ ≅ u₂}
    {Q : v ≅ v'} {Q₂ : w ≅ w'} (hs : IsCompatible s s' P Q) (ht : IsCompatible t t' P₂ Q₂)
    (hP : P.hom = 𝟙 u) (hP₂ : P₂.hom = 𝟙 u₂) {σ : u ⟶ u₂} {φ : v ⟶ w} {φ' : v' ⟶ w'}
    (hφ : f ◁ φ ≫ t.hom = s.hom ≫ σ ▷ g) (hφ' : f ◁ φ' ≫ t'.hom = s'.hom ≫ σ ▷ g) :
    Q.hom ≫ φ' = φ ≫ Q₂.hom := by
  rw [IsCompatible, hP, id_whiskerRight, Category.comp_id] at hs
  rw [IsCompatible, hP₂, id_whiskerRight, Category.comp_id] at ht
  refine whiskerLeft_injective_of_iso ι ((cancel_mono t'.hom).1 ?_)
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, hφ', ht, hφ,
    reassoc_of% hs]

end BicatSquare

namespace Alg2

variable {k : Type u} [CommRing k] {B : Alg2 k} {s s' : B ≌ opp B}

/-- The map of contexts' bimodules underlying a map of their elbows. -/
noncomputable def evUnderlying (K : evMor s ≅ evMor s') : space s.hom ≃ₗ[k] space s'.hom :=
  evElt s ≪≫ₗ appEquiv K ≪≫ₗ (evElt s').symm

lemma evElt_evUnderlying (K : evMor s ≅ evMor s') (m : space s.hom) :
    evElt s' (evUnderlying K m) = app K.hom (evElt s m) :=
  (evElt s').apply_symm_apply _

/-- An isomorphism of elbows is one of the bimodules of the contexts. -/
noncomputable def homIsoOfEv (K : evMor s ≅ evMor s') : s.hom ≅ s'.hom :=
  isoMk (evUnderlying K)
    (fun c m => by
      obtain ⟨b, rfl⟩ := (opLin B).surjective c
      refine (evElt s').injective ?_
      rw [evElt_evUnderlying]
      have h := app_ract K.hom (evElt s m) ((1 : B) ⊗ₜ[k] b)
      rw [← evElt_evUnderlying K m, ract_evElt, ract_evElt, ract_one, ract_one] at h
      exact h)
    fun m b => by
      refine (evElt s').injective ?_
      rw [evElt_evUnderlying]
      have h := app_ract K.hom (evElt s m) (b ⊗ₜ[k] (1 : B))
      rw [← evElt_evUnderlying K m, ract_evElt, ract_evElt, show opLin B (1 : B) = 1 from rfl,
        lact_one, lact_one] at h
      exact h

/-- An isomorphism of turned elbows is one of the bimodules of the inverse contexts. -/
noncomputable def invIsoOfCoev (K : coevMor s ≅ coevMor s') : s.inv ≅ s'.inv :=
  isoMk (coevElt s ≪≫ₗ appEquiv K ≪≫ₗ (coevElt s').symm)
    (fun b n => by
      have h := app_lact K.hom (b ⊗ₜ[k] (1 : B)) (coevElt s n)
      obtain ⟨n', hn'⟩ := (coevElt s').surjective (app K.hom (coevElt s n))
      rw [← hn', lact_coevElt, lact_coevElt, show opLin B (1 : B) = 1 from rfl, ract_one,
        ract_one] at h
      show (coevElt s').symm (app K.hom (coevElt s (lact s.inv b n))) =
        lact s'.inv b ((coevElt s').symm (app K.hom (coevElt s n)))
      refine (coevElt s').injective ?_
      rw [← hn', LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      exact h)
    fun n c => by
      obtain ⟨b, rfl⟩ := (opLin B).surjective c
      have h := app_lact K.hom ((1 : B) ⊗ₜ[k] b) (coevElt s n)
      obtain ⟨n', hn'⟩ := (coevElt s').surjective (app K.hom (coevElt s n))
      rw [← hn', lact_coevElt, lact_coevElt] at h
      show (coevElt s').symm (app K.hom (coevElt s (ract s.inv n (opLin B b)))) =
        ract s'.inv ((coevElt s').symm (app K.hom (coevElt s n))) (opLin B b)
      refine (coevElt s').injective ?_
      rw [← hn', LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      simpa using h

/-- An element of the target algebra is determined by its action on the bimodule of the context. -/
lemma eq_of_lact_hom {A : Alg2 k} (e : A ≌ B) {b b' : B}
    (h : ∀ m, lact e.hom b m = lact e.hom b' m) : b = b' := by
  have key : ∀ x : B, b * x = b' * x := fun x => by
    induction x using counitPairing_induction e with
    | zero => simp
    | pairing m n => rw [← counitPairing_lact, ← counitPairing_lact, h]
    | add x y hx hy => rw [mul_add, mul_add, hx, hy]
  simpa using key 1

/-- If a pair of isomorphisms of bimodules keeps the pairing into the source algebra, it keeps the
pairing into the target algebra. -/
lemma counitPairing_comp_of_unitPairing_comp {A : Alg2 k} {e e' : A ≌ B} (p : e.hom ≅ e'.hom)
    (q : e.inv ≅ e'.inv)
    (h : ∀ n m, unitPairing e' (app q.hom n) (app p.hom m) = unitPairing e n m)
    (m : space e.hom) (n : space e.inv) :
    counitPairing e' (app p.hom m) (app q.hom n) = counitPairing e m n := by
  refine eq_of_lact_hom e' fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ y, app p.hom y = x := ⟨app p.inv x, app_hom_app_inv p x⟩
  rw [pairing_assoc, h, ← app_ract, ← app_lact, pairing_assoc]

/-- A map of elbows on the names of their elements. -/
noncomputable instance genMapEv (K : evMor s ≅ evMor s') : GenMap K.hom where
  map := app (homIsoOfEv K).hom
  app_gen m := (evElt_evUnderlying K m).symm

/-- A map of turned elbows on the names of their elements. -/
noncomputable instance genMapCoev (K : coevMor s ≅ coevMor s') : GenMap K.hom where
  map := app (invIsoOfCoev K).hom
  app_gen _ := ((coevElt s').apply_symm_apply _).symm

end Alg2

namespace StellarHom

variable {k : Type u} [CommRing k] {A B : Alg2 k} {S : StellarStructure A} (T : StellarStructure B)
  (e : A ≌ B)
  (τe : BicatSquare (evMor S.context) (evMor T.context) (tensorHom e.hom e.hom)
    (𝟙 (unit : Alg2 k)))
  (τc : BicatSquare (coevMor S.context) (coevMor T.context) (𝟙 (unit : Alg2 k))
    (tensorHom e.hom e.hom))

/-- The elbow of the transferred structure against that of the target. -/
noncomputable def evCompare : evMor (S.transfer e).context ≅ evMor T.context :=
  (((WeakInverse.ofEquivalence e).tensor (WeakInverse.ofEquivalence e)).whiskerLeftPreimage
    ((τe ≪≫ ρ_ _) ≪≫ (toTransfer S e).evIso.symm)).symm

/-- The turned elbow of the transferred structure against that of the target. -/
noncomputable def coevCompare : coevMor (S.transfer e).context ≅ coevMor T.context :=
  (toTransfer S e).coevIso ≪≫ ((λ_ (coevMor T.context)).symm ≪≫ τc).symm

variable {T}

/-- The squares of the tautological morphism and the given ones agree along the comparison. -/
lemma isCompatible_evCompare :
    BicatSquare.IsCompatible (toTransfer S e).evSquare τe (Iso.refl _) (evCompare T e τe) :=
  BicatSquare.isCompatible_comparisonLeft (toTransfer S e).evIso τe (evCompare T e τe)
    (WeakInverse.whiskerLeft_whiskerLeftPreimage _ _)

/-- The squares of the tautological morphism and the given ones at the turned elbow agree along
the comparison. -/
lemma isCompatible_coevCompare :
    BicatSquare.IsCompatible (toTransfer S e).coevSquare τc (Iso.refl _) (coevCompare T e τc) :=
  BicatSquare.isCompatible_comparisonRight (toTransfer S e).coevIso τc

/-- The comparison of the zigzags. -/
lemma cusp_compare (hcusp : e.hom ◁ T.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ S.cuspIso.hom ▷ e.hom)
    (n : space (S.transfer e).context.inv) (m : space (S.transfer e).context.hom) :
    unitPairing T.context (T.flipInv (app (invIsoOfCoev (coevCompare T e τc)).hom n))
        (app (homIsoOfEv (evCompare T e τe)).hom m) =
      unitPairing (S.transfer e).context ((S.transfer e).flipInv n) m := by
  let f₀ := toTransfer S e
  have hz := (BicatSquare.isCompatible_refl (rightUnitorNat e.hom)).paste
    (((BicatSquare.isCompatible_refl (BicatSquare.id e.hom)).tensor
        (isCompatible_coevCompare e τc)).paste
      ((BicatSquare.isCompatible_refl (associatorNat e.hom e.hom e.hom).mate).paste
        (((isCompatible_evCompare e τe).tensor
            (BicatSquare.isCompatible_refl (BicatSquare.id e.hom))).paste
          (BicatSquare.isCompatible_refl (leftUnitorNat e.hom)))))
  have key₁ := BicatSquare.natural_comparison e.counit hz
    (BicatSquare.isCompatible_refl (BicatSquare.id e.hom)) (by simp [tensorIso_refl]) rfl
    f₀.cusp_natural hcusp
  rw [Iso.refl_hom, Category.comp_id] at key₁
  have h := congrArg (fun φ => app φ (Gen.gen
    (⟨⟨⟨⟨⟨⟩, m, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩, n⟩, ⟨⟩⟩ :
      Gen.carrier (zigzagFst (evMor (S.transfer e).context) (coevMor (S.transfer e).context)))))
    key₁
  rw [app_comp, GenMap.app_gen] at h
  exact (T.app_cuspIso_hom_cuspElt _ _).symm.trans
    (h.trans ((S.transfer e).app_cuspIso_hom_cuspElt _ _))

/-- The comparison of the twists of the elbows. -/
lemma flip_compare (htwist : tensorHom e.hom e.hom ◁ T.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat e.hom e.hom) τe).hom =
      τe.hom ≫ S.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k))
    (m : space (S.transfer e).context.hom) :
    app (homIsoOfEv (evCompare T e τe)).hom ((S.transfer e).flip m) =
      T.flip (app (homIsoOfEv (evCompare T e τe)).hom m) := by
  let i := (WeakInverse.ofEquivalence e).tensor (WeakInverse.ofEquivalence e)
  have key : (evCompare T e τe).hom ≫ T.evTwistIso.hom =
      (S.transfer e).evTwistIso.hom ≫ braiding B B ◁ (evCompare T e τe).hom := by
    simpa using BicatSquare.natural_comparison i.counit (isCompatible_evCompare e τe)
      ((BicatSquare.isCompatible_refl (braidingNat e.hom e.hom)).paste
        (isCompatible_evCompare e τe)) rfl (by simp) (toTransfer S e).evTwist_natural htwist
  have hm : ∀ m, app (homIsoOfEv (evCompare T e τe)).hom m =
      T.flip (app (homIsoOfEv (evCompare T e τe)).hom ((S.transfer e).flip m)) := fun m => by
    have h := congrArg (fun φ => app φ (evElt (S.transfer e).context m)) key
    rw [app_comp, app_comp, (S.transfer e).app_evTwistIso, app_whiskerLeft_cmk,
      show app (evCompare T e τe).hom (evElt (S.transfer e).context m) =
        evElt T.context (app (homIsoOfEv (evCompare T e τe)).hom m) from
        (evElt_evUnderlying _ m).symm,
      show app (evCompare T e τe).hom (evElt (S.transfer e).context ((S.transfer e).flip m)) =
        evElt T.context (app (homIsoOfEv (evCompare T e τe)).hom ((S.transfer e).flip m)) from
        (evElt_evUnderlying _ _).symm] at h
    have h' := (congrArg (app T.evTwistIso.inv) h).trans (T.app_evTwistIso_inv _)
    exact (evElt T.context).injective ((app_inv_app_hom T.evTwistIso _).symm.trans h')
  refine (hm _).trans ?_
  rw [StellarStructure.flip_flip]

/-- The comparison of the twists of the turned elbows. -/
lemma flipInv_compare (htwist : 𝟙 (unit : Alg2 k) ◁ T.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ S.coevTwistIso.hom ▷ tensorHom e.hom e.hom)
    (n : space (S.transfer e).context.inv) :
    app (invIsoOfCoev (coevCompare T e τc)).hom ((S.transfer e).flipInv n) =
      T.flipInv (app (invIsoOfCoev (coevCompare T e τc)).hom n) := by
  have key : (coevCompare T e τc).hom ≫ T.coevTwistIso.hom =
      (S.transfer e).coevTwistIso.hom ≫ (coevCompare T e τc).hom ▷ braiding B B := by
    simpa using BicatSquare.natural_comparison (λ_ (𝟙 (unit : Alg2 k)))
      (isCompatible_coevCompare e τc) ((isCompatible_coevCompare e τc).paste
        (BicatSquare.isCompatible_refl (braidingNat e.hom e.hom)))
      rfl (by simp) (toTransfer S e).coevTwist_natural htwist
  have hn : ∀ n, app (invIsoOfCoev (coevCompare T e τc)).hom n =
      T.flipInv (app (invIsoOfCoev (coevCompare T e τc)).hom ((S.transfer e).flipInv n)) :=
    fun n => by
    have h := congrArg (fun φ => app φ (coevElt (S.transfer e).context n)) key
    rw [app_comp, app_comp, (S.transfer e).app_coevTwistIso, app_whiskerRight_cmk,
      show app (coevCompare T e τc).hom (coevElt (S.transfer e).context n) =
        coevElt T.context (app (invIsoOfCoev (coevCompare T e τc)).hom n) from
        ((coevElt T.context).apply_symm_apply _).symm,
      show app (coevCompare T e τc).hom
          (coevElt (S.transfer e).context ((S.transfer e).flipInv n)) =
        coevElt T.context
          (app (invIsoOfCoev (coevCompare T e τc)).hom ((S.transfer e).flipInv n)) from
        ((coevElt T.context).apply_symm_apply _).symm] at h
    have h' := (congrArg (app T.coevTwistIso.inv) h).trans (T.app_coevTwistIso_inv _)
    exact (coevElt T.context).injective ((app_inv_app_hom T.coevTwistIso _).symm.trans h')
  refine (hn _).trans ?_
  rw [StellarStructure.flipInv_flipInv]

/-- The comparison of the deaths of a circle. -/
lemma cap_compare {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) {l' : B →ₗ[k] k}
    (hl' : IsSymmetricTrace l')
    (hcap : 𝟙 (unit : Alg2 k) ◁ capHom T.context hl' ≫ (BicatSquare.id (𝟙 (unit : Alg2 k))).hom =
      (BicatSquare.paste τc τe).hom ≫ capHom S.context hl ▷ 𝟙 (unit : Alg2 k))
    (n : space (S.transfer e).context.inv) (m : space (S.transfer e).context.hom) :
    l' (unitPairing T.context (app (invIsoOfCoev (coevCompare T e τc)).hom n)
        (app (homIsoOfEv (evCompare T e τe)).hom m)) =
      transferTrace e l hl (unitPairing (S.transfer e).context n m) := by
  have key := BicatSquare.natural_comparison (λ_ (𝟙 (unit : Alg2 k)))
    ((isCompatible_coevCompare e τc).paste (isCompatible_evCompare e τe))
    (BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (unit : Alg2 k)))) (by simp) rfl
    ((toTransfer S e).cap_natural hl (isSymmetricTrace_transferTrace e l hl)
      (transferTrace_counitPairing e l hl)) hcap
  rw [Iso.refl_hom, Category.comp_id] at key
  have h := congrArg (fun φ => app φ (Gen.gen
    ((m, n) : Gen.carrier (coevMor (S.transfer e).context ≫ evMor (S.transfer e).context)))) key
  rw [app_comp, GenMap.app_gen] at h
  exact (app_capHom T.context hl' _ _).symm.trans
    (h.trans (app_capHom (S.transfer e).context _ _ _))

/-- The two comparisons keep the pairing into the algebra, when the squares commute with the death
of a zigzag and the twist of the turned elbow. -/
lemma unitPairing_compare (hcusp : e.hom ◁ T.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ S.cuspIso.hom ▷ e.hom)
    (htwist : 𝟙 (unit : Alg2 k) ◁ T.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ S.coevTwistIso.hom ▷ tensorHom e.hom e.hom)
    (n : space (S.transfer e).context.inv) (m : space (S.transfer e).context.hom) :
    unitPairing T.context (app (invIsoOfCoev (coevCompare T e τc)).hom n)
        (app (homIsoOfEv (evCompare T e τe)).hom m) =
      unitPairing (S.transfer e).context n m := by
  have h := cusp_compare e τe τc hcusp ((S.transfer e).flipInv n) m
  rwa [← flipInv_compare e τc htwist, StellarStructure.flipInv_flipInv] at h

/-- The morphism of stellar algebras given by squares commuting with the death of a zigzag and
the two twists. -/
noncomputable def ofSquares (hcusp : e.hom ◁ T.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ S.cuspIso.hom ▷ e.hom)
    (hev : tensorHom e.hom e.hom ◁ T.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat e.hom e.hom) τe).hom =
      τe.hom ≫ S.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k))
    (hcoev : 𝟙 (unit : Alg2 k) ◁ T.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ S.coevTwistIso.hom ▷ tensorHom e.hom e.hom) : StellarHom S T where
  context := e
  iso := equivalenceIsoOfPairing (homIsoOfEv (evCompare T e τe))
    (invIsoOfCoev (coevCompare T e τc)) (counitPairing_comp_of_unitPairing_comp _ _
      (unitPairing_compare e τe τc hcusp hcoev))
  swap_comp := swap_comp_of_app e _ fun y m x => by
    have h : (S.transfer e).flip (transferMk e S.context y m x) =
        transferMk e S.context x (S.flip m) y := (toTransfer S e).flip_homIso y m x
    have h' := (flip_compare e τe hev (transferMk e S.context y m x)).symm
    rw [h] at h'
    exact ((toConj T.context).apply_symm_apply _).symm.trans (congrArg (toConj T.context) h')

variable {hcusp : e.hom ◁ T.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ S.cuspIso.hom ▷ e.hom}
  {hev : tensorHom e.hom e.hom ◁ T.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat e.hom e.hom) τe).hom =
      τe.hom ≫ S.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k)}
  {hcoev : 𝟙 (unit : Alg2 k) ◁ T.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ S.coevTwistIso.hom ▷ tensorHom e.hom e.hom}

/-- The morphism given by squares has the given square at the elbow. -/
lemma evSquare_ofSquares : (ofSquares e τe τc hcusp hev hcoev).evSquare = τe := by
  let f := ofSquares e τe τc hcusp hev hcoev
  let f₀ := toTransfer S e
  let := f₀.genEv; let := f₀.genHom
  have := f₀.isGenerating_genEv; have := f₀.isGenerating_genHom
  have key : f₀.pairHom ◁ (evCompare T e τe).hom ≫ f.evIso.hom = f₀.evIso.hom := by
    refine hom₂_ext_gen fun t => ?_
    obtain ⟨⟨y, m, x⟩, p, q⟩ := t
    refine (app_comp _ _ _).trans ?_
    refine ((congrArg (app f.evIso.hom) ((app_whiskerLeft_cmk _ _ _ _ _).trans
      (congrArg (fun z => cmk _ _ z _) (evElt_evUnderlying _ _).symm))).trans
        (f.app_evIso y m x p q)).trans (f₀.app_evIso y m x p q).symm
  refine Iso.ext ((cancel_epi (tensorHom e.hom e.hom ◁ (evCompare T e τe).hom)).1
    (Eq.trans ?_ (Eq.symm (isCompatible_evCompare e τe))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  simp [f₀]

/-- The morphism given by squares has the given square at the turned elbow. -/
lemma coevSquare_ofSquares : (ofSquares e τe τc hcusp hev hcoev).coevSquare = τc := by
  let f := ofSquares e τe τc hcusp hev hcoev
  let f₀ := toTransfer S e
  let := f₀.genCoev
  have := f₀.isGenerating_genCoev
  have key : (coevCompare T e τc).hom ≫ f.coevIso.hom = f₀.coevIso.hom := by
    refine hom₂_ext_gen fun t => ?_
    obtain ⟨p, n, q⟩ := t
    rw [app_comp]
    exact ((congrArg (app f.coevIso.hom) ((coevElt T.context).apply_symm_apply _).symm).trans
      (f.coevMap_coevName p q n)).trans (f₀.coevMap_coevName p q n).symm
  refine Iso.ext ((cancel_epi (𝟙 (unit : Alg2 k) ◁ (coevCompare T e τc).hom)).1
    (Eq.trans ?_ (Eq.symm (isCompatible_coevCompare e τc))))
  rw [id_whiskerLeft]
  show ((λ_ _).hom ≫ _ ≫ _) ≫ (λ_ (coevMor T.context)).hom ≫ f.coevIso.hom =
    ((λ_ _).hom ≫ f₀.coevIso.hom) ≫ _
  rw [← key]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.comp_id (obj := (unit : Alg2 k) ⟶ tensorObj B B) _).symm.trans
    (congrArg (_ ≫ ·) (id_whiskerRight _ _).symm)

end StellarHom

namespace StellarFrobenius.Hom

open Canon.StellarHom

variable {k : Type u} [CommRing k] {X Y : StellarFrobenius k}

variable (e : X.algebra ≌ Y.algebra)
  (τe : BicatSquare (evMor X.stellar.context) (evMor Y.stellar.context)
    (tensorHom e.hom e.hom) (𝟙 (unit : Alg2 k)))
  (τc : BicatSquare (coevMor X.stellar.context) (coevMor Y.stellar.context)
    (𝟙 (unit : Alg2 k)) (tensorHom e.hom e.hom))

/-- Squares commuting with the deaths of circle and zigzag and with the twists give a morphism of
stellar Frobenius algebras. -/
noncomputable def ofSquares
    (hcap : 𝟙 (unit : Alg2 k) ◁ capHom Y.stellar.context Y.isSymmetric ≫
        (BicatSquare.id (𝟙 (unit : Alg2 k))).hom =
      (BicatSquare.paste τc τe).hom ≫ capHom X.stellar.context X.isSymmetric ▷ 𝟙 (unit : Alg2 k))
    (hcusp : e.hom ◁ Y.stellar.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ X.stellar.cuspIso.hom ▷ e.hom)
    (hev : tensorHom e.hom e.hom ◁ Y.stellar.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat e.hom e.hom) τe).hom =
      τe.hom ≫ X.stellar.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k))
    (hcoev : 𝟙 (unit : Alg2 k) ◁ Y.stellar.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ X.stellar.coevTwistIso.hom ▷ tensorHom e.hom e.hom) : Hom X Y where
  toStellarHom := StellarHom.ofSquares e τe τc hcusp hev hcoev
  frobenius_compatible := (isFrobeniusCompatible_iff _ _ X.isSymmetric _).2 fun m n => by
    have htr : ∀ b, Y.frobenius.counit b =
        transferTrace e X.frobenius.counit X.isSymmetric.trace b := fun b => by
      induction b using unitPairing_induction Y.stellar.context with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | pairing n m =>
        obtain ⟨n, rfl⟩ : ∃ z, app (invIsoOfCoev (coevCompare Y.stellar e τc)).hom z = n :=
          ⟨_, app_hom_app_inv _ n⟩
        obtain ⟨m, rfl⟩ : ∃ z, app (homIsoOfEv (evCompare Y.stellar e τe)).hom z = m :=
          ⟨_, app_hom_app_inv _ m⟩
        rw [cap_compare e τe τc X.isSymmetric Y.isSymmetric hcap,
          unitPairing_compare e τe τc hcusp hcoev]
    exact (htr _).trans (transferTrace_counitPairing e _ _ m n)

end StellarFrobenius.Hom

end Canon
