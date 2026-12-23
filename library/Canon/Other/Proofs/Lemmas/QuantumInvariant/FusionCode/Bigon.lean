import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.BigonTurns
import Canon.Other.Proofs.Lemmas.StateSum.ContractionExcept
import Canon.Other.Proofs.Lemmas.StateSum.PairingTransfer

/-!
# The value of a code does not see bigons

Inserting a bigon puts two opposite neighbours into the words of both sides of its lower circle.
On the side where they are one segment they may be closed, and closing is adjoint to inserting a
turn on the other side. So the term of a colouring is that of the smaller code, times the
dimension of the colour of the bigon when its upper circle has no other crossing.

## Main results

* `Canon.CrossingCode.BigonData.colouredTerm_eq`: the terms of a colouring;
* `Canon.CrossingCode.categoryValue_bigon`: the values.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

universe w v u t

open StringNet (renameEnd renameEnds Block cupEnd capEnd endsObject_colour)
open TuraevViro (reverseEnds)
open TuraevViro.SphereFlattening (reverseEnds_append)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} {F : Fin n → C}
  {F₁ : Fin n₁ → C}

/-- The pairing of the two sides only sees the colours of the right side. -/
theorem sidePairing_colour (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g')
    {R : List (TangleEnd C)} (hR : renameEnds F (c.sideWord j false) = R)
    {φ : 𝟙_ C ⟶ endsObject F (c.sideWord j false)} {ψ : 𝟙_ C ⟶ endsObject F (c.sideWord j true)}
    {φ' : 𝟙_ C ⟶ endsObject id R} {ψ' : 𝟙_ C ⟶ endsObject id (reverseEnds R)}
    (hφ : HEq φ' φ) (hψ : HEq ψ' ψ) :
    c.sidePairing k hF j φ ψ = TuraevViro.statePairing id k R φ' ψ' :=
  (StringNet.statePairing_colour k hR hφ
    (hψ.trans (comp_eqToHom_heq ψ (c.endsObject_sideWord_true hF j)).symm)).symm

/-- A turn inserted on the right is adjoint to opposite neighbours closed on the left. -/
theorem sidePairing_insert_right (hF : ∀ p, F (c.nextUpper p) = F p)
    (hF₁ : ∀ p, F₁ (c₁.nextUpper p) = F₁ p) (j : Fin g') {A B : List (TangleEnd C)}
    {b : TangleEnd C} (hR : renameEnds F (c.sideWord j false) = A ++ B)
    (hR₁ : renameEnds F₁ (c₁.sideWord j false) = A ++ ([b, b.flip] ++ B))
    {i : endsObject F (c.sideWord j false) ⟶ endsObject F₁ (c₁.sideWord j false)}
    (hi : HEq i (padEnds id A B (s := []) (cupEnd id b)))
    {cl : endsObject F₁ (c₁.sideWord j true) ⟶ endsObject F (c.sideWord j true)}
    (hcl : HEq cl (padEnds id (reverseEnds B) (reverseEnds A) (t := []) (capEnd id b)))
    (x : 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (y : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j true)) :
    c₁.sidePairing k hF₁ j (x ≫ i) y = c.sidePairing k hF j x (y ≫ cl) := by
  have eR := endsObject_colour hR
  have eR₁ := endsObject_colour hR₁
  have eL : endsObject F (c.sideWord j true) =
      endsObject id (reverseEnds B ++ ([] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF, hR, reverseEnds_append]; rfl)
  have eL₁ : endsObject F₁ (c₁.sideWord j true) =
      endsObject id (reverseEnds B ++ ([b, b.flip] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF₁, hR₁]; simp [reverseEnds_append, reverseEnds])
  let φ : 𝟙_ C ⟶ endsObject id (A ++ B) := x ≫ eqToHom eR
  let ψ : 𝟙_ C ⟶ endsObject id (reverseEnds B ++ ([b, b.flip] ++ reverseEnds A)) := y ≫ eqToHom eL₁
  rw [sidePairing_colour k hF₁ j hR₁ (φ' := φ ≫ padEnds id A B (s := []) (cupEnd id b))
      (ψ' := ψ ≫ eqToHom (congrArg (endsObject id) (by simp [reverseEnds_append, reverseEnds])))
      (heq_comp rfl eR.symm eR₁.symm (comp_eqToHom_heq ..) hi.symm)
      ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)),
    StringNet.statePairing_cup]
  refine (sidePairing_colour k hF j hR (comp_eqToHom_heq ..) ?_).symm
  exact heq_comp rfl eL₁.symm ((congrArg (endsObject id) (reverseEnds_append A B)).trans eL.symm)
    (comp_eqToHom_heq ..) ((comp_eqToHom_heq ..).trans hcl.symm)

/-- Opposite neighbours closed on the right are adjoint to a turn inserted on the left. -/
theorem sidePairing_insert_left (hF : ∀ p, F (c.nextUpper p) = F p)
    (hF₁ : ∀ p, F₁ (c₁.nextUpper p) = F₁ p) (j : Fin g') {A B : List (TangleEnd C)}
    {b : TangleEnd C} (hR : renameEnds F (c.sideWord j false) = A ++ B)
    (hR₁ : renameEnds F₁ (c₁.sideWord j false) = A ++ ([b, b.flip] ++ B))
    {i : endsObject F (c.sideWord j true) ⟶ endsObject F₁ (c₁.sideWord j true)}
    (hi : HEq i (padEnds id (reverseEnds B) (reverseEnds A) (s := []) (cupEnd id b)))
    {cl : endsObject F₁ (c₁.sideWord j false) ⟶ endsObject F (c.sideWord j false)}
    (hcl : HEq cl (padEnds id A B (t := []) (capEnd id b)))
    (x : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j false))
    (y : 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    c₁.sidePairing k hF₁ j x (y ≫ i) = c.sidePairing k hF j (x ≫ cl) y := by
  have eR := endsObject_colour hR
  have eR₁ := endsObject_colour hR₁
  have eL : endsObject F (c.sideWord j true) =
      endsObject id (reverseEnds B ++ ([] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF, hR, reverseEnds_append]; rfl)
  have eL₁ : endsObject F₁ (c₁.sideWord j true) =
      endsObject id (reverseEnds B ++ ([b, b.flip] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF₁, hR₁]; simp [reverseEnds_append, reverseEnds])
  let φ : 𝟙_ C ⟶ endsObject id (A ++ ([b, b.flip] ++ B)) := x ≫ eqToHom eR₁
  let ψ : 𝟙_ C ⟶ endsObject id (reverseEnds B ++ reverseEnds A) := y ≫ eqToHom eL
  rw [sidePairing_colour k hF₁ j hR₁ (φ' := φ) (comp_eqToHom_heq ..)
      (ψ' := ψ ≫ padEnds id (reverseEnds B) (reverseEnds A) (s := []) (cupEnd id b) ≫
        eqToHom (congrArg (endsObject id) (by simp [reverseEnds_append, reverseEnds])))
      (heq_comp rfl eL.symm ((endsObject_colour (renameEnds_sideWord_true hF₁ j)).trans
        (by rw [hR₁])).symm (comp_eqToHom_heq ..) ((comp_eqToHom_heq ..).trans hi.symm)),
    ← StringNet.statePairing_cap]
  exact (sidePairing_colour k hF j hR
    (heq_comp rfl eR₁.symm eR.symm (comp_eqToHom_heq ..) hcl.symm)
    ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))).symm

end Canon.CrossingCode

namespace Canon.StringNet

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] {κ : Type t} {F : κ → C}

/-- Collections that contract and close at one place to one block have the same scalar. -/
theorem Block.scalarValue_eq_of_closes {L M : List (Block F)} {B₁ B₂ B' : Block F}
    {a : TangleEnd κ} (hn₁ : (Block.darts (L ++ B₁ :: M)).Nodup)
    (hn₂ : (Block.darts (L ++ B₂ :: M)).Nodup)
    (he₁ : ∃ z, Block.Evaluates (L ++ B₁ :: M) z) (he₂ : ∃ z, Block.Evaluates (L ++ B₂ :: M) z)
    (hc₁ : Block.Closes a B₁ B') (hc₂ : Block.Closes a B₂ B') :
    Block.scalarValue k (L ++ B₁ :: M) = Block.scalarValue k (L ++ B₂ :: M) := by
  obtain ⟨z₁, h₁⟩ := he₁
  obtain ⟨z₂, h₂⟩ := he₂
  have m₁ : Block.Move a (L ++ B₁ :: M) (B' :: (L ++ M)) := .close List.perm_middle hc₁
  have m₂ : Block.Move a (L ++ B₂ :: M) (B' :: (L ++ M)) := .close List.perm_middle hc₂
  have e₁ := Block.Evaluates.of_value (m₁.nodup hn₁)
    ((Block.Value.of_evaluates h₁).of_move hn₁ m₁)
  have e₂ := Block.Evaluates.of_value (m₂.nodup hn₂)
    ((Block.Value.of_evaluates h₂).of_move hn₂ m₂)
  rw [Block.scalarValue_eq k hn₁ h₁, Block.scalarValue_eq k hn₂ h₂,
    Block.Evaluates.unique (m₁.nodup hn₁) e₁ e₂]

/-- Inserting a turn and then closing it multiplies by the dimension, whatever names the ends
have. -/
theorem comp_eq_qdim_smul {X Y : C} {A B : List (TangleEnd C)} {b : TangleEnd C}
    (eX : X = endsObject id (A ++ ([] ++ B))) (eY : Y = endsObject id (A ++ ([b, b.flip] ++ B)))
    {i : X ⟶ Y} {cl : Y ⟶ X} (hi : HEq i (padEnds id A B (s := []) (cupEnd id b)))
    (hcl : HEq cl (padEnds id A B (t := []) (capEnd id b))) :
    i ≫ cl = qdim k b.1 • 𝟙 X := by
  subst eX eY
  rw [eq_of_heq hi, eq_of_heq hcl]
  exact padEnds_cupEnd_comp_capEnd (F := id) k A B b

end Canon.StringNet

namespace Canon.CrossingCode

universe w v u t

open StringNet (renameEnd renameEnds Block cupEnd capEnd endsObject_colour)
open TuraevViro (reverseEnds)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} {F₁ : Fin n₁ → C}

namespace BigonData

include k in
/-- A side with a turn inserted may be the side of the smaller code and the turn apart. -/
theorem fills_side (d : BigonData c c₁) (h : c.IsSimple)
    (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) {j : Fin g'} {left : Bool}
    {l r : List (TangleEnd (Fin n))} {u v : TangleEnd (Fin n₁)}
    (hw : c.sideWord j left = l ++ r)
    (hw₁ : c₁.sideWord j left = l.map d.endMap ++ ([u, v] ++ r.map d.endMap))
    (hv : renameEnd F₁ v = (renameEnd F₁ u).flip)
    {i : endsObject (F₁ ∘ d.old) (c.sideWord j left) ⟶ endsObject F₁ (c₁.sideWord j left)}
    (hi : HEq i (padEnds id (renameEnds (F₁ ∘ d.old) l) (renameEnds (F₁ ∘ d.old) r) (s := [])
      (cupEnd id (renameEnd F₁ u))))
    (x : 𝟙_ C ⟶ endsObject (F₁ ∘ d.old) (c.sideWord j left))
    {τ : 𝟙_ C ⟶ endsObject F₁ [u, v]} (hτ : HEq τ (cupEnd id (renameEnd F₁ u))) :
    Block.Fills [⟨[u, v], τ⟩, Block.relabel (d.endObject_endMap h hF₁) ⟨_, x⟩]
      ⟨c₁.sideWord j left, x ≫ i⟩ := by
  have hcol : ∀ L : List (TangleEnd (Fin n)),
      renameEnds F₁ (L.map d.endMap) = renameEnds (F₁ ∘ d.old) L := fun L => by
    rw [renameEnds, List.map_map]
    exact List.map_congr_left fun a _ => d.renameEnd_endMap h hF₁ a
  have e : endsObject (F₁ ∘ d.old) (c.sideWord j left) =
      endsObject F₁ (l.map d.endMap ++ r.map d.endMap) := by
    rw [hw, ← List.map_append]
    exact (StringNet.endsObject_relabel (d.endObject_endMap h hF₁) _).symm
  have e₁ : endsObject F₁ (c₁.sideWord j left) =
      endsObject F₁ (l.map d.endMap ++ ([u, v] ++ r.map d.endMap)) := congrArg _ hw₁
  convert Block.fills_insert_turn k (hcol l) (hcol r) hv (x ≫ eqToHom e) τ hτ
    ((x ≫ i) ≫ eqToHom e₁) ?_ using 1
  · refine congrArg (fun B => [_, B]) (Block.ext' (by simp [Block.relabel, hw]) ?_)
    exact (comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm
  · exact Block.ext' hw₁ (comp_eqToHom_heq ..).symm
  · refine (comp_eqToHom_heq ..).trans (heq_comp rfl ?_ ?_
      ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)).symm hi)
    · exact endsObject_colour (by simp [hw, List.map_append])
    · refine endsObject_colour ?_
      rw [hw₁]
      simp [← hcol, hv]

/-- The scalar of the larger code on inserted turns is a multiple of that of the smaller. -/
theorem scalarValue_insert (d : BigonData c c₁) (h : c.IsSimple) (hP : c.IsPlanar)
    (hP₁ : c₁.IsPlanar) (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) {U V : List (Fin n)}
    {p q : Fin n₁} (hpq : p = d.fst ∧ q = d.snd ∨ p = d.snd ∧ q = d.fst)
    (hU : c.lower d.low = U ++ V) (hU₁ : c₁.lower d.low = U.map d.old ++ ([p, q] ++ V.map d.old))
    {iR : endsObject (F₁ ∘ d.old) (c.sideWord d.low false) ⟶
      endsObject F₁ (c₁.sideWord d.low false)}
    (hiR : HEq iR (padEnds id (renameEnds (F₁ ∘ d.old) (U.map (c.sideEnd false)))
      (renameEnds (F₁ ∘ d.old) (V.map (c.sideEnd false))) (s := [])
      (cupEnd id (renameEnd F₁ (c₁.sideEnd false p)))))
    {iL : endsObject (F₁ ∘ d.old) (c.sideWord d.low true) ⟶
      endsObject F₁ (c₁.sideWord d.low true)}
    (hiL : HEq iL (padEnds id (renameEnds (F₁ ∘ d.old) (V.reverse.map (c.sideEnd true)))
      (renameEnds (F₁ ∘ d.old) (U.reverse.map (c.sideEnd true))) (s := [])
      (cupEnd id (renameEnd F₁ (c₁.sideEnd true q)))))
    (x : ∀ j, 𝟙_ C ⟶ endsObject (F₁ ∘ d.old) (c.sideWord j false))
    (y : ∀ j, 𝟙_ C ⟶ endsObject (F₁ ∘ d.old) (c.sideWord j true))
    (x' : ∀ j, 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j false))
    (y' : ∀ j, 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j true))
    (hx : ∀ j, j ≠ d.low → HEq (x' j) (x j)) (hy : ∀ j, j ≠ d.low → HEq (y' j) (y j))
    (hx₀ : x' d.low = x d.low ≫ iR) (hy₀ : y' d.low = y d.low ≫ iL) :
    Block.scalarValue k (c₁.sideBlocks x' y') =
      (qdim k (F₁ d.fst) * if c.upper d.up = [] then qdim k (F₁ d.fst) else 1) *
        Block.scalarValue k (c.sideBlocks x y) := by
  have h₁ := d.isSimple h
  set hE := d.endObject_endMap h hF₁
  obtain ⟨z₁, hz₁⟩ := hP₁.exists_evaluates x' y'
  obtain ⟨z, hz⟩ := hP.exists_evaluates x y
  have hv : ∀ left, renameEnd F₁ (c₁.sideEnd left q) =
      (renameEnd F₁ (c₁.sideEnd left p)).flip := fun left => by
    rw [renameEnd_sideEnd hF₁, renameEnd_sideEnd hF₁]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [d.colour_snd h hF₁, d.isPositive_snd] <;>
        cases left <;> cases c₁.isPositive d.fst <;> rfl
  have hturn : ∀ {a a' : TangleEnd (Fin n₁)}, renameEnd F₁ a' = (renameEnd F₁ a).flip →
      ∃ τ : 𝟙_ C ⟶ endsObject F₁ [a, a'], HEq τ (cupEnd id (renameEnd F₁ a)) :=
    fun {a a'} ha => ⟨cupEnd id (renameEnd F₁ a) ≫ eqToHom
      (endsObject_colour (F := F₁) (l := [a, a'])
        (l' := [renameEnd F₁ a, (renameEnd F₁ a).flip])
        (congrArg (fun e => [renameEnd F₁ a, e]) ha)).symm,
      comp_eqToHom_heq ..⟩
  have hv' : renameEnd F₁ (c₁.sideEnd true p) = (renameEnd F₁ (c₁.sideEnd true q)).flip := by
    rw [hv true, TangleEnd.flip_flip]
  obtain ⟨τR, hR⟩ := hturn (hv false)
  obtain ⟨τL, hL⟩ := hturn hv'
  have hmap : ∀ left (W : List (Fin n)), (W.map d.old).map (c₁.sideEnd left) =
      (W.map (c.sideEnd left)).map d.endMap := fun left W => by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => d.sideEnd_old left a
  have hwR₁ : c₁.sideWord d.low false = (U.map (c.sideEnd false)).map d.endMap ++
      ([c₁.sideEnd false p, c₁.sideEnd false q] ++ (V.map (c.sideEnd false)).map d.endMap) := by
    simp [sideWord, hU₁, ← hmap]
  have hwL₁ : c₁.sideWord d.low true = (V.reverse.map (c.sideEnd true)).map d.endMap ++
      ([c₁.sideEnd true q, c₁.sideEnd true p] ++
        (U.reverse.map (c.sideEnd true)).map d.endMap) := by
    simp [sideWord, hU₁, ← hmap, List.map_reverse]
  have fR := d.fills_side k h hF₁ (show c.sideWord d.low false =
    U.map (c.sideEnd false) ++ V.map (c.sideEnd false) by simp [sideWord, hU])
    hwR₁ (hv false) hiR (x d.low) hR
  have fL := d.fills_side k h hF₁ (show c.sideWord d.low true =
    V.reverse.map (c.sideEnd true) ++ U.reverse.map (c.sideEnd true) by simp [sideWord, hU])
    hwL₁ hv' hiL (y d.low) hL
  set TR : Block F₁ := ⟨_, τR⟩
  set TL : Block F₁ := ⟨_, τL⟩
  set S := c.sideBlocks x y with hS
  let blocks₁ := fun j => ([⟨_, y' j⟩, ⟨_, x' j⟩] : List (Block F₁))
  let blocks := fun j => ([⟨_, y j⟩, ⟨_, x j⟩] : List (Block (F₁ ∘ d.old)))
  have hblocks : ∀ j, j ≠ d.low → blocks₁ j = (blocks j).map (Block.relabel hE) := fun j hj => by
    simp only [blocks₁, blocks, List.map_cons, List.map_nil]
    exact congrArg₂ (fun a b => [a, b])
      (Block.ext' (d.sideWord_of_ne hj true) ((hy j hj).trans (comp_eqToHom_heq ..).symm))
      (Block.ext' (d.sideWord_of_ne hj false) ((hx j hj).trans (comp_eqToHom_heq ..).symm))
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (List.mem_finRange d.low)
  have hne : d.low ∉ P ∧ d.low ∉ Q := by
    have hn := List.nodup_finRange g'
    rw [hPQ, List.nodup_append] at hn
    exact ⟨fun hA => hn.2.2 d.low hA d.low List.mem_cons_self rfl, (List.nodup_cons.1 hn.2.1).1⟩
  set P' := (P.flatMap blocks).map (Block.relabel hE)
  set Q' := (Q.flatMap blocks).map (Block.relabel hE)
  have hP' : ∀ {W : List (Fin g')}, d.low ∉ W →
      W.flatMap blocks₁ = (W.flatMap blocks).map (Block.relabel hE) := fun {W} hW => by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun j hj => hblocks j fun e => hW (e ▸ hj)
  set BR : Block F₁ := ⟨_, x d.low ≫ iR⟩
  set BL : Block F₁ := ⟨_, y d.low ≫ iL⟩
  set RR : Block F₁ := Block.relabel hE ⟨_, x d.low⟩
  set RL : Block F₁ := Block.relabel hE ⟨_, y d.low⟩
  have eS₁ : c₁.sideBlocks x' y' = P' ++ ([BL, BR] ++ Q') := by
    show (List.finRange g').flatMap blocks₁ = _
    rw [hPQ, List.flatMap_append, List.flatMap_cons, hP' hne.1, hP' hne.2]
    simp only [blocks₁, hx₀, hy₀, BL, BR, P', Q']
  have eS : S.map (Block.relabel hE) = P' ++ ([RL, RR] ++ Q') := by
    show ((List.finRange g').flatMap blocks).map _ = _
    rw [hPQ, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append]
    rfl
  have hn₁ := h₁.nodup_darts_sideBlocks x' y'
  have hn : (Block.darts S).Nodup := h.nodup_darts_sideBlocks x y
  have hmem : ∀ a, a ∈ Block.darts S := fun a => by
    have : Block.darts S = c.sideWords.flatten := by
      rw [← c.map_word_sideBlocks x y, Block.darts, List.flatMap_def]
    rw [this]; exact h.mem_sideWords a
  have hT := d.evaluates_turns k h hF₁ hpq τR hR τL hL hn hmem hz
  rw [eS] at hT
  rw [eS₁] at hz₁ hn₁
  have p₁ : (P' ++ ([BL, BR] ++ Q')).Perm ((P' ++ Q' ++ [BL]) ++ [BR]) := by
    classical
    rw [List.perm_iff_count]; intro a; simp [List.count_cons]; omega
  have p₂ : ((P' ++ Q' ++ [BL]) ++ [TR, RR]).Perm ((P' ++ Q' ++ [TR, RR]) ++ [BL]) := by
    classical
    rw [List.perm_iff_count]; intro a; simp [List.count_cons]; omega
  have p₃ : ((P' ++ Q' ++ [TR, RR]) ++ [TL, RL]).Perm (TR :: TL :: (P' ++ ([RL, RR] ++ Q'))) := by
    classical
    rw [List.perm_iff_count]; intro a; simp [List.count_cons]; omega
  have hT₁ : Block.Evaluates (TR :: TL :: (P' ++ ([RL, RR] ++ Q'))) z₁ :=
    .similar (Block.Similar.of_perm p₃.symm) (fL _ _ (.similar (Block.Similar.of_perm p₂.symm)
      (fR _ _ (.similar (Block.Similar.of_perm p₁.symm) hz₁))))
  have hnT : (Block.darts (TR :: TL :: (P' ++ ([RL, RR] ++ Q')))).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hn₁
    have eR : BR.word = (U.map (c.sideEnd false)).map d.endMap ++
      ([c₁.sideEnd false p, c₁.sideEnd false q] ++ (V.map (c.sideEnd false)).map d.endMap) := hwR₁
    have eL : BL.word = (V.reverse.map (c.sideEnd true)).map d.endMap ++
      ([c₁.sideEnd true q, c₁.sideEnd true p] ++
        (U.reverse.map (c.sideEnd true)).map d.endMap) := hwL₁
    have eR' : RR.word =
        (U.map (c.sideEnd false)).map d.endMap ++ (V.map (c.sideEnd false)).map d.endMap := by
      simp [RR, Block.relabel, sideWord, hU]
    have eL' : RL.word = (V.reverse.map (c.sideEnd true)).map d.endMap ++
        (U.reverse.map (c.sideEnd true)).map d.endMap := by
      simp [RL, Block.relabel, sideWord, hU]
    have eTR : TR.word = [c₁.sideEnd false p, c₁.sideEnd false q] := rfl
    have eTL : TL.word = [c₁.sideEnd true q, c₁.sideEnd true p] := rfl
    rw [List.perm_iff_count]
    intro a
    simp only [Block.darts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, eR, eL, eR', eL', eTR, eTL, List.count_append]
    omega
  rw [Block.scalarValue_eq k (h₁.nodup_darts_sideBlocks x' y') (eS₁ ▸ hz₁),
    Block.scalarValue_eq k hn hz, Block.Evaluates.unique hnT hT₁ hT]
  exact endScalar_smul _ _

/-- The term of a colouring after a bigon is inserted. -/
theorem colouredTerm_eq (d : BigonData c c₁) (h : c.IsSimple) (hP : c.IsPlanar)
    (hP₁ : c₁.IsPlanar) (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x)
    (hd : qdim k (F₁ d.fst) ≠ 0) :
    c₁.colouredTerm k hF₁ = (if c.upper d.up = [] then qdim k (F₁ d.fst) else 1) *
      c.colouredTerm k (d.colour_nextUpper h hF₁) := by
  classical
  have h₁ := d.isSimple h
  have hF := d.colour_nextUpper h hF₁
  obtain ⟨U, V, p, q, hpq, hU, hU₁⟩ := d.exists_lower_eq
  set dim := qdim k (F₁ d.fst)
  set fac : k := if c.upper d.up = [] then dim else 1
  have hcol : ∀ L : List (TangleEnd (Fin n)),
      renameEnds F₁ (L.map d.endMap) = renameEnds (F₁ ∘ d.old) L := fun L => by
    rw [renameEnds, List.map_map]
    exact List.map_congr_left fun a _ => d.renameEnd_endMap h hF₁ a
  have hv : renameEnd F₁ (c₁.sideEnd false q) = (renameEnd F₁ (c₁.sideEnd false p)).flip := by
    rw [renameEnd_sideEnd hF₁, renameEnd_sideEnd hF₁]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [d.colour_snd h hF₁, d.isPositive_snd] <;> cases c₁.isPositive d.fst <;> rfl
  set b := renameEnd F₁ (c₁.sideEnd false p)
  set A := renameEnds (F₁ ∘ d.old) (U.map (c.sideEnd false))
  set B := renameEnds (F₁ ∘ d.old) (V.map (c.sideEnd false))
  have hR : renameEnds (F₁ ∘ d.old) (c.sideWord d.low false) = A ++ B := by
    simp [sideWord, hU, A, B]
  have hR₁ : renameEnds F₁ (c₁.sideWord d.low false) = A ++ ([b, b.flip] ++ B) := by
    rw [sideWord, cond_false, hU₁, ← hv]
    simp [A, B, b, ← hcol, List.map_map, Function.comp_def, d.sideEnd_old]
  have hA : renameEnds (F₁ ∘ d.old) (U.reverse.map (c.sideEnd true)) = reverseEnds A := by
    simp only [A, TuraevViro.reverseEnds_eq, renameEnds, List.map_map, ← List.map_reverse]
    exact List.map_congr_left fun a _ => renameEnd_sideEnd_true hF a
  have hB : renameEnds (F₁ ∘ d.old) (V.reverse.map (c.sideEnd true)) = reverseEnds B := by
    simp only [B, TuraevViro.reverseEnds_eq, renameEnds, List.map_map, ← List.map_reverse]
    exact List.map_congr_left fun a _ => renameEnd_sideEnd_true hF a
  have hb : renameEnd F₁ (c₁.sideEnd true q) = b := by
    rw [renameEnd_sideEnd_true hF₁, hv, TangleEnd.flip_flip]
  have hbd : qdim k b.1 = dim := by
    show qdim k (F₁ (c₁.sideEnd false p).1) = _
    rw [(colour_sideEnd hF₁ false p).1]
    rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · rw [d.colour_snd h hF₁]
  have eR : endsObject (F₁ ∘ d.old) (c.sideWord d.low false) =
      endsObject id (A ++ ([] ++ B)) := endsObject_colour hR
  have eR₁ := endsObject_colour hR₁
  have eL : endsObject (F₁ ∘ d.old) (c.sideWord d.low true) =
      endsObject id (reverseEnds B ++ ([] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF, hR, TuraevViro.SphereFlattening.reverseEnds_append]; rfl)
  have eL₁ : endsObject F₁ (c₁.sideWord d.low true) =
      endsObject id (reverseEnds B ++ ([b, b.flip] ++ reverseEnds A)) := endsObject_colour (by
    rw [renameEnds_sideWord_true hF₁, hR₁]
    simp [TuraevViro.SphereFlattening.reverseEnds_append, reverseEnds])
  let iR := eqToHom eR ≫ padEnds id A B (s := []) (cupEnd id b) ≫ eqToHom eR₁.symm
  let cR := eqToHom eR₁ ≫ padEnds id A B (t := []) (capEnd id b) ≫ eqToHom eR.symm
  let iL := eqToHom eL ≫ padEnds id (reverseEnds B) (reverseEnds A) (s := []) (cupEnd id b) ≫
    eqToHom eL₁.symm
  let cL := eqToHom eL₁ ≫ padEnds id (reverseEnds B) (reverseEnds A) (t := []) (capEnd id b) ≫
    eqToHom eL.symm
  have hiR : HEq iR (padEnds id A B (s := []) (cupEnd id b)) :=
    (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hcR : HEq cR (padEnds id A B (t := []) (capEnd id b)) :=
    (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hiL : HEq iL (padEnds id (reverseEnds B) (reverseEnds A) (s := []) (cupEnd id b)) :=
    (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hcL : HEq cL (padEnds id (reverseEnds B) (reverseEnds A) (t := []) (capEnd id b)) :=
    (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hcomR : iR ≫ cR = dim • 𝟙 _ := by
    rw [StringNet.comp_eq_qdim_smul k eR eR₁ hiR hcR, hbd]
  have hcomL : iL ≫ cL = dim • 𝟙 _ := by
    rw [StringNet.comp_eq_qdim_smul k eL eL₁ hiL hcL, hbd]
  have eW : ∀ j, j ≠ d.low → ∀ left, endsObject (F₁ ∘ d.old) (c.sideWord j left) =
      endsObject F₁ (c₁.sideWord j left) := fun j hj left => by
    rw [d.sideWord_of_ne hj]
    exact (StringNet.endsObject_relabel (d.endObject_endMap h hF₁) _).symm
  let E := fun j (hj : j ≠ d.low) left =>
    Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (eW j hj left))
  have hEq : ∀ j hj left (a : 𝟙_ C ⟶ endsObject (F₁ ∘ d.old) (c.sideWord j left)),
      HEq (E j hj left a) a := fun j hj left a => by
    simp [E, Linear.homCongr_apply]
  rw [show fac * c.colouredTerm k hF = pairingContraction (c.sidePairing k hF)
    (c.sidePairing_flip_bijective hF) (fun x y => (fac • h.scalarMap k) x y) by
      unfold colouredTerm pairingContraction
      simp [Finset.mul_sum, IsSimple.scalarMap_apply]]
  refine pairingContraction_congr_except (c.sidePairing k hF) (c.sidePairing_flip_bijective hF)
    (c₁.sidePairing k hF₁) (c₁.sidePairing_flip_bijective hF₁) d.low
    (fun j hj => E j hj false) (fun j hj => E j hj true) (fun j hj x y => ?_)
    (fac • h.scalarMap k) (h₁.scalarMap k) (fun x y x' y' hx hy => ?_)
  · let R := renameEnds (F₁ ∘ d.old) (c.sideWord j false)
    have hR' : renameEnds F₁ (c₁.sideWord j false) = R := by rw [d.sideWord_of_ne hj]; exact hcol _
    let x₀ : 𝟙_ C ⟶ endsObject id R := x ≫ eqToHom (endsObject_colour rfl)
    let y₀ : 𝟙_ C ⟶ endsObject id (reverseEnds R) :=
      y ≫ eqToHom (endsObject_colour (renameEnds_sideWord_true hF j))
    rw [sidePairing_colour k hF₁ j hR' (φ' := x₀) (ψ' := y₀)
        ((comp_eqToHom_heq ..).trans (hEq j hj false x).symm)
        ((comp_eqToHom_heq ..).trans (hEq j hj true y).symm)]
    exact (sidePairing_colour k hF j rfl (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)).symm
  -- the scalar on inserted turns
  have key : ∀ e e', h₁.scalarMap k (Function.update x' d.low (e ≫ iR))
      (Function.update y' d.low (e' ≫ iL)) = dim * (fac • h.scalarMap k)
        (Function.update x d.low e) (Function.update y d.low e') := fun e e' => by
    simp only [_root_.smul_apply, IsSimple.scalarMap_apply, smul_eq_mul, ← mul_assoc]
    refine d.scalarValue_insert k h hP hP₁ hF₁ hpq hU hU₁ hiR (iL := iL) ?_ _ _ _ _
      (fun j hj => ?_) (fun j hj => ?_) (by simp) (by simp)
    · rw [hA, hB, hb]; exact hiL
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, hx j hj]; exact hEq j hj false _
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, hy j hj]; exact hEq j hj true _
  have hclose : ∀ {Y X : C} {i : X ⟶ Y} {cl : Y ⟶ X}, i ≫ cl = dim • 𝟙 X → ∀ a : 𝟙_ C ⟶ Y,
      a ≫ cl = (dim⁻¹ • (a ≫ cl ≫ i)) ≫ cl := fun {Y X i cl} hic a => by
    simp [Linear.smul_comp, Category.assoc, hic, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ hd]
  have hwR₁ : c₁.sideWord d.low false = (U.map (c.sideEnd false)).map d.endMap ++
      ([c₁.sideEnd false p, c₁.sideEnd false q] ++ (V.map (c.sideEnd false)).map d.endMap) := by
    simp [sideWord, hU₁, List.map_map, Function.comp_def, d.sideEnd_old]
  have hwL₁ : c₁.sideWord d.low true = (V.reverse.map (c.sideEnd true)).map d.endMap ++
      ([c₁.sideEnd true q, c₁.sideEnd true p] ++
        (U.reverse.map (c.sideEnd true)).map d.endMap) := by
    simp [sideWord, hU₁, List.map_reverse, List.map_map, Function.comp_def, d.sideEnd_old]
  have hflip : ∀ left, left = c₁.isPositive d.fst →
      c₁.sideEnd left q = (c₁.sideEnd left p).flip := fun left e => by
    subst e
    have hpred : c₁.nextUpper.symm d.snd = d.fst := by
      rw [← d.nextUpper_fst h, Equiv.symm_apply_apply]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [sideEnd, d.isPositive_snd, hpred] <;>
        cases c₁.isPositive d.fst <;> rfl
  cases hσ : c₁.isPositive d.fst
  · -- the right side may be closed
    have hq := hflip false hσ.symm
    have inv : ∀ (a : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.low false)) (Y),
        h₁.scalarMap k (Function.update x' d.low a) Y =
          dim⁻¹ * h₁.scalarMap k (Function.update x' d.low (a ≫ cR ≫ iR)) Y := fun a Y => by
      rw [← smul_eq_mul, ← _root_.smul_apply, ← MultilinearMap.map_update_smul]
      simp only [IsSimple.scalarMap_apply]
      obtain ⟨B', hc, hc'⟩ := Block.exists_closes
        (hwR₁.trans (by rw [hq])) (eR.trans (endsObject_colour (l' := A ++ ([] ++ B))
          (List.map_append.trans (congrArg₂ (· ++ ·) (hcol _) (hcol _)))).symm)
        (cl := cR) (by rw [hcol, hcol]; exact hcR) (hclose hcomR a)
      obtain ⟨L, M, hL, -⟩ := exists_sideBlocks_update x' Y d.low
      rw [hL, hL]
      exact Block.scalarValue_eq_of_closes k (hL a ▸ h₁.nodup_darts_sideBlocks _ _)
        (hL _ ▸ h₁.nodup_darts_sideBlocks _ _) (hL a ▸ hP₁.exists_evaluates _ _)
        (hL _ ▸ hP₁.exists_evaluates _ _) hc hc'
    have hS := sum_pairingDualBasis_adjoint (c₁.sidePairing k hF₁ d.low)
      (c₁.sidePairing_flip_bijective hF₁ d.low) (c.sidePairing k hF d.low)
      (c.sidePairing_flip_bijective hF d.low) (Linear.rightComp k (𝟙_ C) cR)
      (Linear.rightComp k (𝟙_ C) iL)
      (fun a a' => sidePairing_insert_left k hF hF₁ d.low hR hR₁ hiL hcR a a')
      (LinearMap.mk₂ k (fun e e' => h₁.scalarMap k (Function.update x' d.low (e ≫ iR))
        (Function.update y' d.low e')) (fun e e' e'' => by simp)
        (fun r e e' => by simp [Linear.smul_comp]) (fun e e' e'' => by simp)
        (fun r e e' => by simp))
      (Module.finBasis k _) (Module.finBasis k _)
    simp only [LinearMap.mk₂_apply, Linear.rightComp_apply, key, Category.assoc] at hS
    rw [Finset.sum_congr rfl fun a _ => inv _ _, ← Finset.mul_sum, hS, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · -- the left side may be closed
    have hq := hflip true hσ.symm
    have hp : c₁.sideEnd true p = (c₁.sideEnd true q).flip := by rw [hq, TangleEnd.flip_flip]
    have inv : ∀ (X) (a : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.low true)),
        h₁.scalarMap k X (Function.update y' d.low a) =
          dim⁻¹ * h₁.scalarMap k X (Function.update y' d.low (a ≫ cL ≫ iL)) := fun X a => by
      rw [← smul_eq_mul, ← MultilinearMap.map_update_smul]
      simp only [IsSimple.scalarMap_apply]
      obtain ⟨B', hc, hc'⟩ := Block.exists_closes
        (hwL₁.trans (by rw [hp])) (eL.trans (endsObject_colour (l' := reverseEnds B ++
            ([] ++ reverseEnds A))
          (List.map_append.trans (congrArg₂ (· ++ ·) ((hcol _).trans hB)
              ((hcol _).trans hA)))).symm)
        (cl := cL) (by rw [hcol, hcol, hA, hB, hb]; exact hcL) (hclose hcomL a)
      obtain ⟨L, M, -, hL⟩ := exists_sideBlocks_update X y' d.low
      rw [hL, hL]
      exact Block.scalarValue_eq_of_closes k (hL a ▸ h₁.nodup_darts_sideBlocks _ _)
        (hL _ ▸ h₁.nodup_darts_sideBlocks _ _) (hL a ▸ hP₁.exists_evaluates _ _)
        (hL _ ▸ hP₁.exists_evaluates _ _) hc hc'
    have hS := sum_pairingDualBasis_adjoint (c.sidePairing k hF d.low)
      (c.sidePairing_flip_bijective hF d.low) (c₁.sidePairing k hF₁ d.low)
      (c₁.sidePairing_flip_bijective hF₁ d.low) (Linear.rightComp k (𝟙_ C) iR)
      (Linear.rightComp k (𝟙_ C) cL)
      (fun a a' => (sidePairing_insert_right k hF hF₁ d.low hR hR₁ hiR hcL a a').symm)
      (LinearMap.mk₂ k (fun e e' => h₁.scalarMap k (Function.update x' d.low e)
        (Function.update y' d.low (e' ≫ iL))) (fun e e' e'' => by simp)
        (fun r e e' => by simp) (fun e e' e'' => by simp)
        (fun r e e' => by simp [Linear.smul_comp]))
      (Module.finBasis k _) (Module.finBasis k _)
    simp only [LinearMap.mk₂_apply, Linear.rightComp_apply, key, Category.assoc] at hS
    rw [Finset.sum_congr rfl fun a _ => inv _ _, ← Finset.mul_sum, ← hS, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end BigonData

variable {ι : Type t} [Fintype ι] (J : ι → C)

/-- A bigon between planar codes does not change the value. -/
theorem categoryValue_bigon (hJ : ∀ a, qdim k (J a) ≠ 0) (h : c.IsSimple) (hP : c.IsPlanar)
    (hP₁ : c₁.IsPlanar) (hb : c.IsBigon c₁) :
    c₁.categoryValue k J = c.categoryValue k J := by
  obtain ⟨d⟩ := hb.nonempty_data
  have h₁ := d.isSimple h
  have hmem : ∀ i r, d.old r ∈ c₁.upper i ↔ r ∈ c.upper i := fun i r => by
    rcases eq_or_ne i d.up with rfl | hi
    · simp [d.upper₁_eq, d.upper_eq, d.old_injective.eq_iff, d.old_ne_fst, d.old_ne_snd]
    · simp [d.upper_of_ne i hi, d.old_injective.eq_iff]
  have congrF : ∀ {F F' : Fin n → C} (_ : F = F') (hF : ∀ p, F (c.nextUpper p) = F p)
      (hF' : ∀ p, F' (c.nextUpper p) = F' p), c.colouredTerm k hF = c.colouredTerm k hF' := by
    rintro F _ rfl _ _; rfl
  rw [h₁.categoryValue_eq k J, h.categoryValue_eq k J]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hfst : h₁.segmentColour J col d.fst = J (col d.up) := by
    rw [IsSimple.segmentColour,
      (IsSimple.upperCircle_eq_iff h₁ (i := d.up)).2 (by simp [d.upper₁_eq])]
  have hF₁ := h₁.segmentColour_nextUpper J col
  have hcol : h₁.segmentColour J col ∘ d.old = h.segmentColour J col :=
    funext fun r => congrArg (fun i => J (col i))
      (h₁.upperCircle_eq_iff.2 ((hmem _ r).2 (h.upperCircle_eq_iff.1 rfl)))
  rw [d.colouredTerm_eq k h hP hP₁ hF₁ (by rw [hfst]; exact hJ _), hfst,
    congrF hcol (d.colour_nextUpper h hF₁) (h.segmentColour_nextUpper J col), ← mul_assoc]
  refine congrArg (· * _) ?_
  have hempty : ∀ i, (c₁.upper i = [] ↔ c.upper i = [] ∧ i ≠ d.up) := fun i => by
    rcases eq_or_ne i d.up with rfl | hi
    · simp [d.upper₁_eq]
    · simp [d.upper_of_ne i hi, hi]
  have hfac : (if c.upper d.up = [] then qdim k (J (col d.up)) else 1) =
      ∏ i, if i = d.up then (if c.upper i = [] then qdim k (J (col i)) else 1) else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ d.up]
    simp
  rw [colourWeight, colourWeight, hfac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = d.up <;> by_cases hn : c.upper i = [] <;> simp [hempty, hi, hn]

end Canon.CrossingCode
