import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockRename
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Unique

/-!
# Whether blocks contract depends on their words

A collection whose words are those of a collection that contracts, with the edges renamed,
contracts too, whatever its colours and vectors, and so does a collection from which empty blocks
have been left out.

## Main results

* `Canon.StringNet.Block.exists_evaluates_of_words`;
* `Canon.StringNet.Block.exists_evaluates_of_append`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace List

variable {α β : Type*} {f : α → β}

/-- A permutation of the images is the image of a permutation. -/
theorem exists_perm_map_eq {M M' : List β} (h : M.Perm M') :
    ∀ l : List α, l.map f = M → ∃ l', l.Perm l' ∧ l'.map f = M' := by
  induction h with
  | nil => exact fun l hl => ⟨l, .refl l, hl⟩
  | cons x _ ih =>
    intro l hl
    obtain ⟨a, l₀, rfl, rfl, hl₀⟩ := map_eq_cons_iff.1 hl
    obtain ⟨l', hp, hl'⟩ := ih l₀ hl₀
    exact ⟨a :: l', hp.cons a, by rw [map_cons, hl']⟩
  | swap x y _ =>
    intro l hl
    obtain ⟨a, l₀, rfl, rfl, hl₀⟩ := map_eq_cons_iff.1 hl
    obtain ⟨b, l₁, rfl, rfl, rfl⟩ := map_eq_cons_iff.1 hl₀
    exact ⟨b :: a :: l₁, .swap b a l₁, rfl⟩
  | trans _ _ ih ih' =>
    intro l hl
    obtain ⟨l', hp, hl'⟩ := ih l hl
    obtain ⟨l'', hp', hl''⟩ := ih' l' hl'
    exact ⟨l'', hp.trans hp', hl''⟩

end List

namespace Canon.StringNet.Block

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} {F : κ → C} {F' : κ' → C}

/-- Blocks with empty words are scalars. -/
theorem exists_eq_map_nil : ∀ S : List (Block F), (∀ B ∈ S, B.word = []) →
    ∃ zs : List (End (𝟙_ C)), S = zs.map fun z => ⟨[], z⟩
  | [], _ => ⟨[], rfl⟩
  | B :: S, h => by
    obtain ⟨zs, rfl⟩ := exists_eq_map_nil S fun B hB => h B (List.mem_cons_of_mem _ hB)
    obtain ⟨z, rfl⟩ := exists_eq_mk B (h B List.mem_cons_self)
    exact ⟨z :: zs, rfl⟩

variable [PivotalCategory C]

private theorem exists_rotation_words {g : κ → κ'} : ∀ {S U : List (Block F)},
    List.Forall₂ IsRotation S U → ∀ S' : List (Block F'),
      S'.map word = S.map (fun B => renameEnds g B.word) →
      ∃ U', List.Forall₂ IsRotation S' U' ∧ U'.map word = U.map (fun B => renameEnds g B.word)
  | _, _, .nil, S', h => ⟨[], by simp_all, rfl⟩
  | _ :: _, _ :: _, .cons hr hs, S', h => by
    obtain ⟨B', S₀, rfl, hB, hS⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨l, m, φ⟩ := hr
    obtain ⟨U', hU, hUw⟩ := exists_rotation_words hs S₀ hS
    obtain ⟨B'', hB'', hw⟩ := exists_isRotation B' (v := renameEnds g (m ++ l)) (by
      rw [hB]
      simp only [renameEnds, List.map_append]
      exact List.isRotated_append)
    exact ⟨B'' :: U', .cons hB'' hU, by rw [List.map_cons, List.map_cons, hw, hUw]⟩

/-- A collection with the renamed words of one that contracts contracts. -/
theorem exists_evaluates_of_words {S : List (Block F)} {z : End (𝟙_ C)} (h : Evaluates S z)
    (g : κ → κ') : ∀ S' : List (Block F'),
      S'.map word = S.map (fun B => renameEnds g B.word) → ∃ z', Evaluates S' z' := by
  induction h with
  | scalar zs =>
    intro S' hw
    obtain ⟨zs', rfl⟩ := exists_eq_map_nil S' fun B hB => by
      have := List.mem_map_of_mem (f := word) hB
      rw [hw] at this
      obtain ⟨_, hB', e⟩ := List.mem_map.1 this
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hB'
      exact e.symm
    exact ⟨_, .scalar zs'⟩
  | @step S T z hs _ ih =>
    intro S' hw
    cases hs with
    | close u a φ R =>
      obtain ⟨B, R', rfl, hB, hR⟩ := List.map_eq_cons_iff.1 hw
      obtain ⟨φ', rfl⟩ := exists_eq_mk B (hB.trans (show renameEnds g (u ++ ([a, a.flip] ++ [])) =
        renameEnds g u ++ ([renameEnd g a, (renameEnd g a).flip] ++ []) by simp [TangleEnd.flip]))
      obtain ⟨z', hz'⟩ := ih (apply (renameEnds g u) [] (t := []) φ' (capEnd F' (renameEnd g a)) ::
        R') (by simp [apply, hR])
      exact ⟨z', .step (.close _ _ φ' R') hz'⟩
    | join u a x φ ψ R =>
      obtain ⟨B, R₁, rfl, hB, hR₁⟩ := List.map_eq_cons_iff.1 hw
      obtain ⟨B', R', rfl, hB', hR⟩ := List.map_eq_cons_iff.1 hR₁
      obtain ⟨φ', rfl⟩ := exists_eq_mk B (hB.trans (show renameEnds g (u ++ ([a] ++ [])) =
        renameEnds g u ++ ([renameEnd g a] ++ []) by simp))
      obtain ⟨ψ', rfl⟩ := exists_eq_mk B' (hB'.trans (show renameEnds g (a.flip :: x) =
        (renameEnd g a).flip :: renameEnds g x by simp [TangleEnd.flip]))
      obtain ⟨z', hz'⟩ := ih (apply (renameEnds g u) [] φ'
        (bend (renameEnd g a) (renameEnds g x) ψ') :: R') (by simp [apply, hR])
      exact ⟨z', .step (.join _ _ _ φ' ψ' R') hz'⟩
  | @similar S T z hs _ ih =>
    intro S' hw
    obtain ⟨U, hU, hp⟩ := hs
    obtain ⟨U', hU', hUw⟩ := exists_rotation_words hU S' hw
    obtain ⟨T', hp', hTw⟩ := List.exists_perm_map_eq (hp.map fun B => renameEnds g B.word) U' hUw
    obtain ⟨z', hz'⟩ := ih T' hTw
    exact ⟨z', .similar ⟨U', hU', hp'⟩ hz'⟩

/-- A collection with a value still has one when blocks with empty words are left out. -/
theorem Value.exists_of_append {S : List (Block F)} {z : End (𝟙_ C)} (h : Value S z) :
    ∀ E R : List (Block F), S.Perm (E ++ R) → (∀ B ∈ E, B.word = []) → ∃ z', Value R z' := by
  induction h with
  | @scalar S zs hs =>
    intro E R hp _
    have hnil : darts S = [] := List.perm_nil.1 (darts_map_nil zs ▸ hs.darts_perm)
    obtain ⟨zs', rfl⟩ := exists_eq_map_nil R fun B hB =>
      List.flatMap_eq_nil_iff.1 hnil B (hp.mem_iff.2 (List.mem_append_right _ hB))
    exact ⟨_, .scalar zs' (.refl _)⟩
  | @move a S T z hm _ ih =>
    intro E R hp hE
    classical
    have inR : ∀ B ∈ S, B.word ≠ [] → B ∈ R := fun B hB hne =>
      (List.mem_append.1 (hp.mem_iff.1 hB)).resolve_left fun h => hne (hE B h)
    cases hm with
    | @close R₀ B B' hS hc =>
      have hB : B ∈ R := inR B (hS.mem_iff.2 List.mem_cons_self) (List.ne_nil_of_mem hc.mem.1)
      have h₀ : R₀.Perm (E ++ R.erase B) :=
        ((hS.symm.trans hp).trans (((List.perm_cons_erase hB).append_left E).trans
          List.perm_middle)).cons_inv
      obtain ⟨z', hz'⟩ := ih E (B' :: R.erase B) ((h₀.cons B').trans List.perm_middle.symm) hE
      exact ⟨z', .move (.close (List.perm_cons_erase hB) hc) hz'⟩
    | @join R₀ B₁ B₂ B' hS hj =>
      have h₁ : B₁ ∈ R := inR B₁ (hS.mem_iff.2 List.mem_cons_self) (List.ne_nil_of_mem hj.mem.1)
      have h₀ : (B₂ :: R₀).Perm (E ++ R.erase B₁) :=
        ((hS.symm.trans hp).trans (((List.perm_cons_erase h₁).append_left E).trans
          List.perm_middle)).cons_inv
      have h₂ : B₂ ∈ R.erase B₁ :=
        (List.mem_append.1 (h₀.mem_iff.1 List.mem_cons_self)).resolve_left fun h =>
          List.ne_nil_of_mem hj.mem.2 (hE B₂ h)
      have h₃ : R₀.Perm (E ++ (R.erase B₁).erase B₂) :=
        (h₀.trans (((List.perm_cons_erase h₂).append_left E).trans List.perm_middle)).cons_inv
      obtain ⟨z', hz'⟩ := ih E (B' :: (R.erase B₁).erase B₂)
        ((h₃.cons B').trans List.perm_middle.symm) hE
      exact ⟨z', .move (.join ((List.perm_cons_erase h₁).trans
        ((List.perm_cons_erase h₂).cons B₁)) hj) hz'⟩

/-- Empty blocks may be left out of a collection that contracts. -/
theorem exists_evaluates_of_append {E R : List (Block F)} {z : End (𝟙_ C)}
    (h : Evaluates (E ++ R) z) (hE : ∀ B ∈ E, B.word = []) (hn : (darts R).Nodup) :
    ∃ z', Evaluates R z' :=
  let ⟨z', hz'⟩ := (Value.of_evaluates h).exists_of_append E R (.refl _) hE
  ⟨z', .of_value hn hz'⟩

end Canon.StringNet.Block

end
