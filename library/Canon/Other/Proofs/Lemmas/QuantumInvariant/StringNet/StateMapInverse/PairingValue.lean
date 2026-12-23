import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.BlockBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Pairing

/-!
# The pairing of states as a value of two blocks

The nested evaluations by which a word is paired with the reversed word are turns closed from the
inside out, so two blocks with reversed words evaluate to the pairing of their vectors.

## Main results

* `Canon.StringNet.Block.statePairing_smul_id`: the pairing by nested turns.
* `Canon.StringNet.Block.evaluates_statePairing`: the value of two blocks with reversed words.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds endsPairing)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} (F : κ → C)

namespace Block

variable {F}

/-- A word followed by its reverse may be closed in a drawing. -/
theorem Drawn.nested : ∀ (L : List (TangleEnd κ)) (l r : List (TangleEnd κ))
    {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F (l ++ ((L ++ reverseEnds L) ++ r))},
    Drawn (l ++ ((L ++ reverseEnds L) ++ r)) S v →
      Drawn (l ++ ([] ++ r)) S (v ≫ padEnds F l r (t := []) (capBundle F L))
  | [], l, r, S, v, h => h.of_heq rfl (heq_of_eq (by
      have : padEnds F l r (s := ([] ++ reverseEnds [])) (t := []) (capBundle F []) = 𝟙 _ := by
        erw [capBundle_nil]
        exact padEnds_eqToHom (F := F) l r (s := []) (t := []) rfl
      exact ((congrArg (v ≫ ·) this).trans (Category.comp_id v)).symm))
  | a :: L, l, r, S, v, h => by
    have h₁ := Drawn.nested L (l ++ [a]) ([a.flip] ++ r)
      (h.of_heq (ℓ' := (l ++ [a]) ++ ((L ++ reverseEnds L) ++ ([a.flip] ++ r)))
        (by simp [reverseEnds]) (comp_eqToHom_heq v (congrArg (endsObject F)
          (by simp [reverseEnds] : l ++ ((a :: L ++ reverseEnds (a :: L)) ++ r) =
            (l ++ [a]) ++ ((L ++ reverseEnds L) ++ ([a.flip] ++ r))))).symm)
    have h₂ := (h₁.of_heq (ℓ' := l ++ ([a, a.flip] ++ r)) (by simp)
      (comp_eqToHom_heq _ (congrArg (endsObject F) (by simp :
        (l ++ [a]) ++ ([] ++ ([a.flip] ++ r)) = l ++ ([a, a.flip] ++ r)))).symm).cap l r a
    refine h₂.of_heq rfl ?_
    rw [capBundle_cons]
    erw [padEnds_comp, padEnds_comp, padEnds_eqToHom F l r
      (by simp [reverseEnds] :
        (a :: L) ++ reverseEnds (a :: L) = [a] ++ ((L ++ reverseEnds L) ++ [a.flip]))]
    simp only [Category.assoc]
    refine heq_comp rfl rfl rfl HEq.rfl ((eqToHom_comp_heq ..).trans (HEq.trans ?_
      (eqToHom_comp_heq ..).symm))
    refine heq_comp (by simp) (by simp) rfl
      ((padEnds_padEnds F [a] [a.flip] l r (t := []) (capBundle F L)).trans
        (SlicedNet.padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm (eqToHom_comp_heq ..)

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The pairing is the two vectors side by side, closed from the inside out. -/
theorem statePairing_smul_id (L : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    TuraevViro.statePairing F k L φ ψ • 𝟙 (𝟙_ C) =
      (((φ ≫ eqToHom (congrArg (endsObject F) (List.append_nil L).symm)) ≫
        padEnds F L [] (s := []) (t := reverseEnds L) ψ) ≫
          eqToHom (congrArg (endsObject F) (by simp :
            L ++ (reverseEnds L ++ []) = [] ++ ((L ++ reverseEnds L) ++ [])))) ≫
        padEnds F [] [] (t := []) (capBundle F L) := by
  let _ := endsPairing F L
  change endScalar k (catTrace (φ ≫ TuraevViro.bendState F k L ψ)) • 𝟙 (𝟙_ C) = _
  rw [catTrace_unit, endScalar_smul_id, TuraevViro.bendState_apply]
  have e₁ : HEq (padEnds F L [] (s := []) (t := reverseEnds L) ψ)
      ((tensorListAppendIso (endObject F) L []).hom ≫ endsObject F L ◁ ψ ≫
        (tensorListAppendIso (endObject F) L (reverseEnds L)).inv) :=
    padEnds_nil_right F L (s := []) (t := reverseEnds L) ψ
  have e₂ := padEnds_nil_nil (F := F) (t := []) (capBundle F L)
  refine eq_of_heq (HEq.symm ?_)
  refine HEq.trans (heq_comp rfl (by simp) rfl (g' := capBundle F L)
    (f' := (φ ≫ eqToHom (congrArg (endsObject F) (List.append_nil L).symm)) ≫
      (tensorListAppendIso (endObject F) L []).hom ≫ endsObject F L ◁ ψ ≫
        (tensorListAppendIso (endObject F) L (reverseEnds L)).inv)
    ((comp_eqToHom_heq ..).trans (heq_comp rfl rfl (by simp) HEq.rfl e₁)) e₂) (heq_of_eq ?_)
  simp only [capBundle, tensorListAppendIso_nil_right, Category.assoc]
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Iso.inv_hom_id_assoc]
  congr 1
  dsimp [endsObject]
  monoidal


/-- Two blocks with reversed words evaluate to the pairing of their vectors. -/
theorem evaluates_statePairing (L : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    Evaluates [(⟨reverseEnds L, ψ⟩ : Block F), ⟨L, φ⟩]
      (TuraevViro.statePairing F k L φ ψ • 𝟙 (𝟙_ C)) := by
  have h₁ : Drawn L [(⟨L, φ⟩ : Block F)] φ :=
    (Drawn.nil.insert [] [] L φ).of_heq (List.append_nil L)
      ((heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (s := []) φ))
  have h₂ := (h₁.of_heq (ℓ' := L ++ []) (List.append_nil L).symm
    (comp_eqToHom_heq φ (congrArg (endsObject F) (List.append_nil L).symm)).symm).insert L []
      (reverseEnds L) ψ
  have h₃ := (Drawn.nested L [] [] (h₂.of_heq (ℓ' := [] ++ ((L ++ reverseEnds L) ++ [])) (by simp)
    (comp_eqToHom_heq _ (congrArg (endsObject F) (by simp :
      L ++ (reverseEnds L ++ []) = [] ++ ((L ++ reverseEnds L) ++ [])))).symm)).evaluates k
  exact (congrArg (Evaluates _) (statePairing_smul_id k L φ ψ)).mpr h₃

end Block

end Canon.StringNet
