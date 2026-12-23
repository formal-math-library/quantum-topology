import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.BlockBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Cylinder.FlatteningMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Pairing

/-!
# The pairing of states through nested caps

The pairing of a state with a state of the reversed word puts the two side by side and closes the
word against its reverse by nested caps. So pairing with two states side by side closes
the tail against the first and pairs what is left with the second.

## Main definitions

* `Canon.TuraevViro.sideBySide`: two vectors side by side.
* `Canon.TuraevViro.contractTail`: the tail of a word closed against a vector.

## Main results

* `Canon.TuraevViro.statePairing_eq`: the pairing through nested caps.
* `Canon.TuraevViro.statePairing_append`: the pairing of a juxtaposition.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.TuraevViro

open StringNet
open SphereFlattening (reverseEnds_append)
open SlicedNet (padEnds_congr padEnds_interchange)

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} (F : κ → C)

/-- Two vectors side by side. -/
def sideBySide {l m : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F l)
    (ψ : 𝟙_ C ⟶ endsObject F m) : 𝟙_ C ⟶ endsObject F (l ++ m) :=
  φ ≫ eqToHom (congrArg (endsObject F) (List.append_nil l).symm) ≫
    padEnds F l [] (s := []) (t := m) ψ ≫
      eqToHom (congrArg (endsObject F) (by simp : l ++ (m ++ []) = l ++ m))

/-- A word closed against a vector of the reversed word. -/
def closeAgainst (m : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds m)) :
    endsObject F m ⟶ 𝟙_ C :=
  eqToHom (congrArg (endsObject F) (List.append_nil m).symm) ≫
    padEnds F m [] (s := []) (t := reverseEnds m) ψ ≫
      eqToHom (congrArg (endsObject F)
        (by simp : m ++ (reverseEnds m ++ []) = m ++ reverseEnds m)) ≫ capBundle F m

/-- The vector on a longer word with its tail closed against a vector. -/
def contractTail {l m : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F (l ++ m))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds m)) : 𝟙_ C ⟶ endsObject F l :=
  φ ≫ eqToHom (congrArg (endsObject F) (by simp : l ++ m = l ++ (m ++ []))) ≫
    padEnds F l [] (s := m) (t := []) (closeAgainst F m ψ) ≫
      eqToHom (congrArg (endsObject F) (by simp : l ++ ([] ++ []) = l))

/-- Nested caps of a juxtaposition are nested. -/
theorem capBundle_append : ∀ l m : List (TangleEnd κ),
    HEq (capBundle F (l ++ m))
      (padEnds F l (reverseEnds l) (t := []) (capBundle F m) ≫ capBundle F l)
  | [], m => by
    rw [capBundle_nil]
    refine HEq.trans ?_ (heq_of_eq (Category.comp_id _).symm)
    exact (padEnds_nil_nil (t := []) (capBundle F m)).symm
  | a :: l, m => by
    have ih := capBundle_append l m
    show HEq (capBundle F (a :: (l ++ m))) _
    rw [capBundle_cons, capBundle_cons]
    refine (eqToHom_comp_heq ..).trans ?_
    simp only [← Category.assoc]
    refine endsComp_heq F (t := [a, a.flip]) (t' := [a, a.flip]) (u := []) (u' := [])
      (g := capEnd F a) (g' := capEnd F a) ?_ rfl rfl ?_ HEq.rfl
    · simp [reverseEnds, reverseEnds_append]
    refine HEq.trans (padEnds_congr (t := []) (t' := []) rfl rfl
        (by simp [reverseEnds_append]) rfl ih) ?_
    refine (heq_of_eq (padEnds_comp F (u := []) [a] [a.flip] _ _)).trans ?_
    refine endsComp_heq F ?_ rfl rfl ?_ HEq.rfl
    · simp [reverseEnds]
    refine ((padEnds_padEnds F (t := []) l (reverseEnds l) [a] [a.flip] (capBundle F m)).trans
        ?_).trans
      (comp_eqToHom_heq ..).symm
    exact padEnds_congr rfl (by simp [reverseEnds]) rfl rfl HEq.rfl

/-- A state closed against two states side by side is closed against the first, then the second. -/
theorem sideBySide_comp_capBundle_append {l m : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ m)) (e : 𝟙_ C ⟶ endsObject F (reverseEnds m))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds l)) :
    sideBySide F φ (sideBySide F e ψ ≫
        eqToHom (congrArg (endsObject F) (reverseEnds_append l m).symm)) ≫ capBundle F (l ++ m) =
      sideBySide F (contractTail F φ e) ψ ≫ capBundle F l := by
  have hi := padEnds_interchange (F := F) (s := m ++ reverseEnds m) (t := []) (s' := [])
    (t' := reverseEnds l) l [] [] (capBundle F m) ψ
  let g : endsObject F (reverseEnds m) ⟶ endsObject F (reverseEnds m ++ reverseEnds l) :=
    eqToHom (congrArg (endsObject F) (List.append_nil (reverseEnds m)).symm) ≫
      padEnds F (reverseEnds m) [] (s := []) (t := reverseEnds l) ψ ≫
        eqToHom (congrArg (endsObject F) (by simp : reverseEnds m ++ (reverseEnds l ++ []) =
          reverseEnds m ++ reverseEnds l))
  let P := padEnds F (l ++ m) [] (s := []) (t := reverseEnds m) e
  let Q := padEnds F (l ++ (m ++ reverseEnds m ++ [])) [] (s := []) (t := reverseEnds l) ψ
  let R := padEnds F l (([] : List (TangleEnd κ)) ++ (reverseEnds l ++ [])) (t := [])
      (capBundle F m)
  let R' := padEnds F l (([] : List (TangleEnd κ)) ++ ([] ++ [])) (t := []) (capBundle F m)
  let Q' := padEnds F (l ++ (([] : List (TangleEnd κ)) ++ [])) [] (s := []) (t := reverseEnds l) ψ
  have hQR : HEq (R' ≫ eqToHom (congrArg (endsObject F)
      (by simp : l ++ (([] : List (TangleEnd κ)) ++ ([] ++ ([] ++ []))) =
        (l ++ ([] ++ [])) ++ ([] ++ []))) ≫ Q')
      (Q ≫ eqToHom (congrArg (endsObject F)
      (by simp : (l ++ (m ++ reverseEnds m ++ [])) ++ (reverseEnds l ++ []) =
        l ++ ((m ++ reverseEnds m) ++ ([] ++ (reverseEnds l ++ []))))) ≫ R) := by
    refine (heq_of_eq hi).trans ((eqToHom_comp_heq ..).trans ?_)
    exact heq_comp rfl rfl (by simp) HEq.rfl (heq_comp rfl rfl (by simp) HEq.rfl
        (comp_eqToHom_heq ..))
  -- the left side
  have hL : HEq (padEnds F (l ++ m) [] (s := []) (e ≫ g ≫
      eqToHom (congrArg (endsObject F) (reverseEnds_append l m).symm)))
      (P ≫ eqToHom (congrArg (endsObject F)
        (by simp : (l ++ m) ++ (reverseEnds m ++ []) =
          (l ++ (m ++ reverseEnds m ++ [])) ++ ([] ++ []))) ≫ Q) := by
    refine (heq_of_eq (padEnds_comp F (s := []) (l ++ m) [] e _)).trans
      (heq_comp rfl rfl (by simp [reverseEnds_append]) HEq.rfl ?_)
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine (padEnds_congr rfl rfl rfl (reverseEnds_append l m) (comp_eqToHom_heq ..)).trans ?_
    refine (padEnds_congr rfl rfl (by simp) (by simp)
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..))).trans ?_
    exact (padEnds_padEnds F (reverseEnds m) [] (l ++ m) [] (s := []) ψ).trans
      (padEnds_congr (by simp) rfl rfl rfl HEq.rfl)
  -- the right side
  have hR : HEq (padEnds F l [] (t := []) (closeAgainst F m e))
      (P ≫ eqToHom (congrArg (endsObject F)
        (by simp : (l ++ m) ++ (reverseEnds m ++ []) =
          l ++ ((m ++ reverseEnds m) ++ ([] ++ ([] ++ []))))) ≫ R') := by
    refine (padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).trans ?_
    refine (heq_of_eq (padEnds_comp F (u := []) l [] _ _)).trans
      (heq_comp (by simp) (by simp) rfl ?_ ?_)
    · exact (padEnds_padEnds F m [] l [] (s := []) e).trans (padEnds_congr rfl rfl rfl rfl HEq.rfl)
    · refine (padEnds_congr (t' := []) rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).trans
        (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
      exact padEnds_congr rfl (by simp) rfl rfl HEq.rfl
  simp only [g, Category.assoc] at hL
  simp only [sideBySide, contractTail, Category.assoc]
  refine eq_of_heq (heq_comp rfl rfl rfl HEq.rfl ?_)
  refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
  refine HEq.trans (b := (P ≫ eqToHom (congrArg (endsObject F)
      (by simp : (l ++ m) ++ (reverseEnds m ++ []) =
        (l ++ (m ++ reverseEnds m ++ [])) ++ ([] ++ []))) ≫ Q) ≫
      eqToHom (congrArg (endsObject F)
      (by simp : (l ++ (m ++ reverseEnds m ++ [])) ++ (reverseEnds l ++ []) =
        l ++ ((m ++ reverseEnds m) ++ ([] ++ (reverseEnds l ++ []))))) ≫ R ≫
      eqToHom (congrArg (endsObject F)
      (by simp : l ++ (([] : List (TangleEnd κ)) ++ ([] ++ (reverseEnds l ++ []))) =
        l ++ reverseEnds l)) ≫ capBundle F l) ?_ ?_
  · refine heq_comp (by simp) (by simp [reverseEnds_append]) rfl hL ?_
    refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
    refine (capBundle_append F l m).trans ?_
    refine heq_comp (by simp) (by simp) rfl (padEnds_congr rfl (by simp) rfl rfl HEq.rfl) ?_
    exact (eqToHom_comp_heq ..).symm
  · simp only [Category.assoc]
    refine HEq.trans (b := P ≫ eqToHom (congrArg (endsObject F)
        (by simp : (l ++ m) ++ (reverseEnds m ++ []) =
          l ++ ((m ++ reverseEnds m) ++ ([] ++ ([] ++ []))))) ≫
              (R' ≫ eqToHom (congrArg (endsObject F)
      (by simp : l ++ (([] : List (TangleEnd κ)) ++ ([] ++ ([] ++ []))) =
        (l ++ ([] ++ [])) ++ ([] ++ []))) ≫ Q') ≫ eqToHom (congrArg (endsObject F)
      (by simp : (l ++ (([] : List (TangleEnd κ)) ++ [])) ++ (reverseEnds l ++ []) =
        l ++ reverseEnds l)) ≫ capBundle F l) ?_ ?_
    · refine heq_comp rfl rfl rfl HEq.rfl ((eqToHom_comp_heq ..).trans
        (HEq.trans ?_ (eqToHom_comp_heq ..).symm))
      rw [← Category.assoc _ R, ← Category.assoc Q]
      exact heq_comp (by simp) (by simp) rfl hQR.symm
        ((eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm)
    · simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _) R', ← Category.assoc P]
      refine heq_comp (by simp) (by simp) rfl hR.symm ?_
      refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ ((eqToHom_comp_heq ..).trans
        (eqToHom_comp_heq ..)).symm)
      refine heq_comp (by simp) (by simp) rfl (padEnds_congr (by simp) rfl rfl rfl HEq.rfl) ?_
      exact (eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The functional of a state of the reversed word is to put it to the right and close. -/
theorem bendState_eq (L : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    bendState F k L ψ = closeAgainst F L ψ := by
  let _ := endsPairing F L
  have h : HEq (padEnds F L [] (s := []) (t := reverseEnds L) ψ) (padLeft F L (s := [])
      (t := reverseEnds L) ψ) :=
    padEnds_nil_right F L (s := []) ψ
  let E := (tensorListAppendIso (endObject F) L (reverseEnds L)).hom ≫
    ε_ (endsObject F (reverseEnds L)) (endsObject F L)
  rw [bendState_apply, closeAgainst, capBundle]
  refine eq_of_heq (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
  refine HEq.trans ?_ (endsComp_heq F (u := []) (u' := []) (g := E) (by simp) (by simp) rfl h.symm
    (eqToHom_comp_heq E (congrArg (endsObject F)
      (by simp : L ++ (reverseEnds L ++ []) = L ++ reverseEnds L))).symm)
  refine HEq.trans ?_ ((eqToHom_comp_heq (padLeft F L (s := []) (t := reverseEnds L) ψ ≫ E)
    (congrArg (endsObject F) (List.append_nil L).symm)))
  refine heq_of_eq ?_
  simp only [padLeft, E]
  have hn : eqToHom (congrArg (endsObject F) (List.append_nil L).symm) ≫
      (tensorListAppendIso (endObject F) L []).hom = (ρ_ (endsObject F L)).inv := by
    rw [tensorListAppendIso_nil_right]; simp
  erw [Category.assoc (tensorListAppendIso (endObject F) L []).hom, reassoc_of% hn,
    Category.assoc, Iso.inv_hom_id_assoc]
  monoidal

/-- A state closed against a state of the reversed word. -/
theorem comp_bendState (L : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    φ ≫ bendState F k L ψ = sideBySide F φ ψ ≫ capBundle F L := by
  simp [bendState_eq, closeAgainst, sideBySide]

variable [IsFiniteSemisimpleSpherical k C]

/-- The pairing is the scalar of the two states side by side with nested caps. -/
theorem statePairing_eq (L : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    statePairing F k L φ ψ = endScalar k (sideBySide F φ ψ ≫ capBundle F L) := by
  rw [← comp_bendState F k L φ ψ, statePairing]
  exact congrArg (endScalar k) (catTrace_unit _)

/-- Pairing with two states side by side is pairing what the first leaves with the second. -/
theorem statePairing_append {l m : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ m)) (e : 𝟙_ C ⟶ endsObject F (reverseEnds m))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds l)) :
    statePairing F k (l ++ m) φ (sideBySide F e ψ ≫
        eqToHom (congrArg (endsObject F) (reverseEnds_append l m).symm)) =
      statePairing F k l (contractTail F φ e) ψ := by
  rw [statePairing_eq, statePairing_eq, sideBySide_comp_capBundle_append F]

end Canon.TuraevViro
