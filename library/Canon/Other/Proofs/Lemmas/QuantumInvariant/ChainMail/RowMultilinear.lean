import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.CapEvaluation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# A row closed by functionals is multilinear in them

In a list without repetitions the closed row is linear in the functional of each of its bundles.
Bundles paired two by two are closed by the functionals of the pairs.

## Main definitions

* `Canon.ChainMail.closeRowMultilinear`

## Main results

* `Canon.ChainMail.closeRow_pairs`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

universe v u w z t

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {κ : Type w} (F : κ → C) {β : Type t} (ends : β → List (TangleEnd κ))

/-- A closed row only depends on the functionals of its bundles. -/
theorem closeRow_congr_fun (φ φ' : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C) :
    ∀ L : List β, (∀ x ∈ L, φ x = φ' x) → closeRow F ends φ L = closeRow F ends φ' L
  | [], _ => rfl
  | x :: L, h => by
    rw [closeRow, closeRow, h x List.mem_cons_self,
      closeRow_congr_fun φ φ' L fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The ends of a row of pairs. -/
theorem flatMap_pairs {γ : Type*} (e₁ e₂ : γ → β) (L : List γ) :
    L.flatMap (fun s => ends (e₁ s) ++ ends (e₂ s)) =
      (L.flatMap fun s => [e₁ s, e₂ s]).flatMap ends := by
  simp [List.flatMap_assoc]

/-- Pairs of functionals make up a row. -/
theorem closeRow_pairs {γ : Type*} (e₁ e₂ : γ → β) (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C) :
    ∀ L : List γ,
      closeRow F (fun s => ends (e₁ s) ++ ends (e₂ s))
          (fun s => closeEnds F (φ (e₁ s)) (φ (e₂ s))) L =
        eqToHom (congrArg (endsObject F) (flatMap_pairs ends e₁ e₂ L)) ≫
          closeRow F ends φ (L.flatMap fun s => [e₁ s, e₂ s])
  | [] => (Category.id_comp _).symm
  | s :: L => by
    rw [closeRow, closeRow_pairs e₁ e₂ φ L, closeEnds_eqToHom F (flatMap_pairs ends e₁ e₂ L)]
    refine (congrArg (_ ≫ ·) (closeEnds_assoc F _ _ _)).trans ?_
    rw [eqToHom_trans_assoc]
    rfl

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RibbonCategory C]

omit [BraidedCategory C] [RibbonCategory C] in
/-- A closed row is linear in the functional of each of its bundles. -/
theorem closeRow_update [DecidableEq β] (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C) (x : β) :
    ∀ L : List β, L.Nodup → x ∈ L →
      (∀ a b, closeRow F ends (Function.update φ x (a + b)) L =
        closeRow F ends (Function.update φ x a) L + closeRow F ends (Function.update φ x b) L) ∧
      ∀ (c : k) a, closeRow F ends (Function.update φ x (c • a)) L =
        c • closeRow F ends (Function.update φ x a) L
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: L, hn, hx => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.1 hn
    by_cases he : y = x
    · subst he
      have hrest : ∀ a, closeRow F ends (Function.update φ y a) L = closeRow F ends φ L :=
        fun a => closeRow_congr_fun F ends _ _ L fun z hz =>
          Function.update_of_ne (ne_of_mem_of_not_mem hz hy) _ _
      refine ⟨fun a b => ?_, fun c a => ?_⟩ <;>
        simp only [closeRow, hrest, Function.update_self]
      · exact closeEnds_add_left F _ _ _
      · exact closeEnds_smul_left F _ _ _
    · obtain ⟨ha, hc⟩ := closeRow_update φ x L hn
        ((List.mem_cons.1 hx).resolve_left (Ne.symm he))
      refine ⟨fun a b => ?_, fun c a => ?_⟩ <;>
        simp only [closeRow, Function.update_of_ne he]
      · rw [ha]; exact closeEnds_add_right F _ _ _
      · rw [hc]; exact closeEnds_smul_right F _ _ _

/-- The closed row of all bundles, as a multilinear map of the functionals. -/
def closeRowMultilinear [Fintype β] :
    MultilinearMap k (fun x : β => endsObject F (ends x) ⟶ 𝟙_ C)
      (endsObject F ((Finset.univ : Finset β).toList.flatMap ends) ⟶ 𝟙_ C) where
  toFun φ := closeRow F ends φ Finset.univ.toList
  map_update_add' φ x a b :=
    (closeRow_update (k := k) F ends φ x _ (Finset.nodup_toList _) (by simp)).1 a b
  map_update_smul' φ x c a :=
    (closeRow_update (k := k) F ends φ x _ (Finset.nodup_toList _) (by simp)).2 c a

end Canon.ChainMail
