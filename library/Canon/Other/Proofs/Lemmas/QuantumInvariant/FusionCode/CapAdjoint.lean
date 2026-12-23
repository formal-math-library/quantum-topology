import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.BundleAdjoint
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Bend
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm

/-!
# Closing a turn is adjoint to inserting one

Under the pairing of the states of a word with those of the reversed word, closing two opposite
neighbours on one of the words is adjoint to inserting a turn at the matching place of the other.

## Main results

* `Canon.StringNet.statePairing_cap`, `Canon.StringNet.statePairing_cup`: the adjunctions.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds reverseEnds_reverseEnds)
open TuraevViro.SphereFlattening (reverseEnds_append)
open SlicedNet (padEnds_congr padEnds_zigzag_left)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} {F : κ → C}

/-- The nested evaluations of two opposite ends close the inner pair first. -/
theorem capBundle_pair (a : TangleEnd κ) :
    HEq (capBundle F [a, a.flip]) (padEnds F [a] [a.flip] (t := []) (capEnd F a.flip) ≫
      capEnd F a) := by
  rw [capBundle_cons F a [a.flip], capBundle_cons F a.flip [], capBundle_nil]
  refine (eqToHom_comp_heq ..).trans (endsComp_heq F (u := []) (u' := []) (by simp [reverseEnds])
    rfl rfl (padEnds_congr rfl rfl (by simp [reverseEnds]) rfl ?_) HEq.rfl)
  refine (eqToHom_comp_heq ..).trans ?_
  erw [padEnds_eqToHom F [a.flip] [a.flip.flip] (s := []) (t := []) rfl]
  exact eqToHom_comp_heq ..

/-- A turn on the second copy of two opposite ends leaves the turn that closes the first. -/
theorem cupEnd_right_comp_capBundle (a : TangleEnd κ) :
    HEq (padEnds F [a, a.flip] [] (s := []) (t := [a, a.flip]) (cupEnd F a) ≫
      eqToHom (congrArg (endsObject F) (by simp [reverseEnds] :
        [a, a.flip] ++ ([a, a.flip] ++ []) = [a, a.flip] ++ reverseEnds [a, a.flip])) ≫
      capBundle F [a, a.flip]) (capEnd F a) := by
  let f : 𝟙_ C ⟶ endsObject F [a, a.flip] := cupEnd F a
  have hz := padEnds_zigzag_left (F := F) (a := a.flip) (b := a) [a] [] f
    (eqToHom (congrArg (endsObject F) (by simp : [a.flip, a] = [a.flip, a.flip.flip])) ≫
      capEnd F a.flip) (by
    refine Eq.trans ?_ (cupEnd_capEnd_right (F := F) a.flip)
    refine eq_of_heq (endsComp_heq F (by simp) (by simp) (by simp)
      (padEnds_congr rfl rfl rfl (by simp) ?_) (padEnds_congr rfl rfl (by simp) rfl ?_))
    · refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
      have : ∀ {b : TangleEnd κ}, a = b → HEq (cupEnd F a) (cupEnd F b) := by rintro _ rfl; rfl
      exact this (TangleEnd.flip_flip a).symm
    · exact eqToHom_comp_heq ..)
  have hn := capBundle_pair (F := F) a
  refine HEq.trans ?_ ((heq_of_eq (Category.id_comp (capEnd F a))))
  refine HEq.trans (endsComp_heq F (u := []) (u' := []) (s' := [a, a.flip]) rfl
    (by simp : _ = [a] ++ ([a.flip, a.flip.flip] ++ [a.flip])) rfl
    (g' := padEnds F [a] [a.flip] (t := []) (capEnd F a.flip) ≫ capEnd F a)
    (comp_eqToHom_heq _ (congrArg (endsObject F) (by simp))).symm
        ((eqToHom_comp_heq ..).trans hn)) ?_
  refine (heq_of_eq (Category.assoc ..).symm).trans ?_
  refine endsComp_heq F (u := []) (u' := []) rfl rfl rfl ?_ HEq.rfl
  refine HEq.trans ?_ ((heq_of_eq hz).trans
    (SlicedNet.id_heq_eqToHom (F := F) (s := [a, a.flip]) rfl (by simp) _).symm)
  refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
  refine endsComp_heq F (by simp) (by simp) (by simp) (comp_eqToHom_heq ..) ?_
  refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
  exact padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..).symm

/-- The transpose of a turn born in the reversed pair closes the pair. -/
theorem bendBundle_cupEnd (a : TangleEnd κ) :
    HEq (bendBundle F [a, a.flip] [] (bundleVector F [] (reverseEnds [a, a.flip])
        (cupEnd F a ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds] :
          [a, a.flip] = reverseEnds [a, a.flip])))))
      (capEnd F a) := by
  set B := cupEnd F a ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds] :
    [a, a.flip] = reverseEnds [a, a.flip]))
  set g := bendBundle F [a, a.flip] [] (bundleVector F [] (reverseEnds [a, a.flip]) B)
  have hg : HEq g (padRight F g [] ≫ capBundle F []) := by
    refine (padEnds_nil_nil g).symm.trans ?_
    refine heq_of_eq ((padEnds_nil_left F [] g).trans ?_)
    rw [capBundle_nil]
    exact (Category.comp_id _).symm
  refine (hg.trans (heq_of_eq (padRight_bendBundle_comp_capBundle [a, a.flip] [] B))).trans
    (HEq.trans ?_ (cupEnd_right_comp_capBundle a))
  refine endsComp_heq F (u := []) (u' := []) (by simp [reverseEnds]) (by simp [reverseEnds]) rfl
    ?_ (eqToHom_comp_heq ..).symm
  exact (padEnds_nil_right F (s := []) [a, a.flip] B).symm.trans
    (padEnds_congr rfl rfl rfl (by simp [reverseEnds]) (comp_eqToHom_heq ..))

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- Closing opposite neighbours of a word is adjoint to a turn born in the reversed word. -/
theorem statePairing_cap (A B : List (TangleEnd κ)) (a : TangleEnd κ)
    (φ : 𝟙_ C ⟶ endsObject F (A ++ ([a, a.flip] ++ B)))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds B ++ reverseEnds A)) :
    TuraevViro.statePairing F k (A ++ B) (φ ≫ padEnds F A B (t := []) (capEnd F a))
        (ψ ≫ eqToHom (congrArg (endsObject F) (reverseEnds_append A B).symm)) =
      TuraevViro.statePairing F k (A ++ ([a, a.flip] ++ B)) φ
        (ψ ≫ padEnds F (reverseEnds B) (reverseEnds A) (s := []) (cupEnd F a) ≫
          eqToHom (congrArg (endsObject F) (by simp [reverseEnds_append, reverseEnds] :
            reverseEnds B ++ ([a, a.flip] ++ reverseEnds A) =
              reverseEnds (A ++ ([a, a.flip] ++ B))))) := by
  have h := statePairing_bendBundle k A [a, a.flip] [] B (cupEnd F a ≫ eqToHom
    (congrArg (endsObject F) (by simp [reverseEnds] :
      [a, a.flip] = reverseEnds [a, a.flip]))) φ ψ
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 2
    exact congrArg _ (eq_of_heq (padEnds_congr rfl rfl rfl rfl (bendBundle_cupEnd a).symm))
  · refine congrArg _ (eq_of_heq ((comp_eqToHom_heq ..).trans ?_))
    refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp [reverseEnds_append, reverseEnds])
      HEq.rfl (HEq.trans ?_ (comp_eqToHom_heq ..).symm)
    exact padEnds_congr rfl rfl rfl (by simp [reverseEnds]) (comp_eqToHom_heq ..)

/-- A turn born in a word is adjoint to closing opposite neighbours of the reversed word. -/
theorem statePairing_cup (A B : List (TangleEnd κ)) (a : TangleEnd κ)
    (φ : 𝟙_ C ⟶ endsObject F (A ++ B))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds B ++ ([a, a.flip] ++ reverseEnds A))) :
    TuraevViro.statePairing F k (A ++ ([a, a.flip] ++ B))
        (φ ≫ padEnds F A B (s := []) (cupEnd F a))
        (ψ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds_append, reverseEnds] :
          reverseEnds B ++ ([a, a.flip] ++ reverseEnds A) =
            reverseEnds (A ++ ([a, a.flip] ++ B))))) =
      TuraevViro.statePairing F k (A ++ B) φ
        (ψ ≫ padEnds F (reverseEnds B) (reverseEnds A) (t := []) (capEnd F a) ≫
          eqToHom (congrArg (endsObject F) (reverseEnds_append A B).symm)) := by
  let φ₁ := φ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds_reverseEnds] :
    A ++ B = reverseEnds (reverseEnds A) ++ reverseEnds (reverseEnds B)))
  rw [← TuraevViro.statePairing_reverseEnds F k _ _ _ (φ' := _ ≫ eqToHom (congrArg (endsObject F)
      (reverseEnds_reverseEnds _).symm)) (comp_eqToHom_heq ..),
    ← TuraevViro.statePairing_reverseEnds F k (A ++ B) _ _ (φ' := φ ≫ eqToHom (congrArg
      (endsObject F) (reverseEnds_reverseEnds _).symm)) (comp_eqToHom_heq ..)]
  refine (TuraevViro.statePairing_congr_word k (by simp [reverseEnds_append, reverseEnds])
      (comp_eqToHom_heq ..)
    ?_).trans ((statePairing_cap k (reverseEnds B) (reverseEnds A) a ψ φ₁).symm.trans
      (TuraevViro.statePairing_congr_word k (reverseEnds_append A B).symm ?_ ?_))
  · refine (comp_eqToHom_heq ..).trans (endsComp_heq F (s := []) (s' := []) rfl
      (by simp [reverseEnds_reverseEnds]) (by simp [reverseEnds_append, reverseEnds])
      (comp_eqToHom_heq ..).symm (HEq.trans ?_ (comp_eqToHom_heq ..).symm))
    exact padEnds_congr (by simp [reverseEnds_reverseEnds]) (by simp [reverseEnds_reverseEnds])
      rfl rfl HEq.rfl
  · exact (comp_eqToHom_heq (ψ ≫ padEnds F _ _ (t := []) (capEnd F a)) _).symm.trans
      (heq_of_eq (Category.assoc ..))
  · exact (comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)

end Canon.StringNet
