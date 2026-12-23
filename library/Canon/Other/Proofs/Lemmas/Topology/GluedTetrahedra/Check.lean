import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.TwoThree

/-!
# Checked lists of moves

A list of moves between tables is checked by computation: renumberings of tetrahedra and of
corners, starring at a centre and its inverse, and cutting two tetrahedra into three and its
inverse, each applied to the first tetrahedra of the table. The tables at both ends of a checked
list have homeomorphic glued spaces.

The computation passes each table on with its numbers evaluated and changes only the entries that
point into the moved tetrahedra, so that the kernel can check lists of hundreds of moves.

## Main definitions

* `Canon.GluedTetrahedra.Move`, `Canon.GluedTetrahedra.checkMoves`.

## Main results

* `Canon.GluedTetrahedra.nonempty_homeomorph_of_checkMoves`
-/

noncomputable section

open Set

namespace Canon.GluedTetrahedra

/-! ### Evaluating numbers before they are passed on -/

/-- Pass on an evaluated number. -/
def forceNat {α : Type*} : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | n + 1, f => f (n + 1)

theorem forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by cases n <;> rfl

/-- Pass on a table with evaluated numbers. -/
def forceTable {α : Type*} : Table → (Table → α) → α
  | [], f => f []
  | X :: T, f => forceNat X.face₀ fun a => forceNat X.face₁ fun b => forceNat X.face₂ fun c =>
      forceNat X.face₃ fun d => forceNat X.ideal fun e => forceTable T fun T' =>
        f (⟨a, b, c, d, e⟩ :: T')

theorem forceTable_eq {α : Type*} : ∀ (T : Table) (f : Table → α), forceTable T f = f T
  | [], _ => rfl
  | X :: T, f => by simp only [forceTable, forceNat_eq, forceTable_eq T]

/-- Equality of tables, as computed. -/
def eqTable : Table → Table → Bool
  | [], [] => true
  | X :: A, Y :: B => Nat.beq X.face₀ Y.face₀ && Nat.beq X.face₁ Y.face₁ &&
      Nat.beq X.face₂ Y.face₂ && Nat.beq X.face₃ Y.face₃ && Nat.beq X.ideal Y.ideal &&
      eqTable A B
  | _, _ => false

theorem eq_of_eqTable : ∀ {A B : Table}, eqTable A B = true → A = B
  | [], [], _ => rfl
  | ⟨_, _, _, _, _⟩ :: A, ⟨_, _, _, _, _⟩ :: B, h => by
    simp only [eqTable, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
    rw [eq_of_eqTable h]

/-! ### Changing few entries -/

/-- A code below `256` is recovered from its map. -/
theorem encode_permOf {c : ℕ} (hc : c < 256) : encode (permOf c) = c := by
  show c / 1 % 4 + 4 * (c / 4 % 4) + 16 * (c / 16 % 4) + 64 * (c / 64 % 4) = c
  omega

/-- An entry is determined by its tetrahedron and its map of corners. -/
theorem entry_div_mod (z : ℕ) : entry (z / 256) (permOf (z % 256)) = z := by
  rw [entry, encode_permOf (Nat.mod_lt z (by omega))]
  omega

/-- The cell with a map applied to every entry. -/
def mapFaces (φ : ℕ → ℕ) (X : Cell) : Cell :=
  ⟨φ X.face₀, φ X.face₁, φ X.face₂, φ X.face₃, X.ideal⟩

theorem mapEntries_eq_mapFaces (g : ℕ → (Fin 4 → Fin 4) → ℕ) {φ : ℕ → ℕ}
    (h : ∀ z, g (z / 256) (permOf (z % 256)) = φ z) (X : Cell) :
    mapEntries g X = mapFaces φ X := by
  obtain ⟨a, b, c, d, e⟩ := X
  simp [mapEntries, mapFaces, Cell.mk', Cell.face, h]

/-- Exchange, as computed. -/
def exchangeFast (A : Table) (i j : ℕ) : Table :=
  ((A.set i (A.getD j default)).set j (A.getD i default)).map (mapFaces fun z =>
    bif Nat.beq (z / 256) i then j * 256 + z % 256
    else bif Nat.beq (z / 256) j then i * 256 + z % 256 else z)

theorem exchangeFast_eq (A : Table) (i j : ℕ) : exchangeFast A i j = exchange A i j := by
  refine List.map_congr_left fun X _ => (mapEntries_eq_mapFaces _ (fun z => ?_) X).symm
  simp only [entry, encode_permOf (Nat.mod_lt z (by omega : 256 > 0)), Bool.cond_eq_ite,
    Nat.beq_eq]
  split_ifs <;> omega

/-- Permuting the corners of one tetrahedron, as computed. -/
def twistFast (A : Table) (i : ℕ) (ρ ρ' : Fin 4 → Fin 4) : Table :=
  let φ := fun z => bif Nat.beq (z / 256) i then entry i (ρ ∘ permOf (z % 256)) else z
  let X := mapFaces φ (A.getD i default)
  (A.map (mapFaces φ)).set i (Cell.mk'
    (fun a => entry (X.face (ρ' a) / 256) (permOf (X.face (ρ' a) % 256) ∘ ρ'))
    (([0, 1, 2, 3].map fun a : Fin 4 => if X.ideal.testBit (ρ' a) then 2 ^ a.val else 0).sum))

theorem twistFast_eq (A : Table) (i : ℕ) (ρ ρ' : Fin 4 → Fin 4) :
    twistFast A i ρ ρ' = twist A i ρ ρ' := by
  have h : mapFaces (fun z => bif Nat.beq (z / 256) i then entry i (ρ ∘ permOf (z % 256)) else z) =
      mapEntries fun u f => entry u (if u = i then ρ ∘ f else f) := by
    funext X
    refine (mapEntries_eq_mapFaces _ (fun z => ?_) X).symm
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
    split_ifs with hz
    · rw [hz]
    · exact entry_div_mod z
  simp only [twistFast, twist, h]

namespace Block

variable (K : Block)

/-- The entry of a face after the block, as computed. -/
def shiftFast (z : ℕ) (b : Fin 4) : ℕ :=
  bif Nat.ble K.oldSize (z / 256) then z - K.oldSize * 256 + K.newSize * 256
  else K.shiftEntry z b

/-- The table after the replacement, as computed. -/
def rebuildFast (A : Table) : Table :=
  (List.range K.newSize).map (fun n => Cell.mk' (K.newEntry A n) (K.ideal A n)) ++
    (A.drop K.oldSize).map fun X =>
      ⟨K.shiftFast X.face₀ 0, K.shiftFast X.face₁ 1, K.shiftFast X.face₂ 2,
        K.shiftFast X.face₃ 3, X.ideal⟩

theorem rebuildFast_eq (A : Table) : K.rebuildFast A = K.rebuild A := by
  have h : ∀ z b, K.shiftFast z b = K.shiftEntry z b := fun z b => by
    rw [shiftFast, Bool.cond_eq_ite]
    split_ifs with hz
    · rw [Nat.ble_eq] at hz
      have hd := entry_div_mod z
      simp only [shiftEntry, backFace, if_neg (not_lt.2 hz), Option.getD_some, Function.id_comp]
      simp only [entry] at hd ⊢
      omega
    · rfl
  refine congrArg _ (List.map_congr_left fun X _ => ?_)
  simp [h, Cell.mk', Cell.face]

/-- The faces outside the block avoid its inner faces, as computed. -/
def checkClean (A : Table) : Bool :=
  let ok := fun (z : ℕ) (c : Fin 4) =>
    bif Nat.ble K.oldSize (z / 256) then true else (K.back (z / 256) (permOf (z % 256) c)).isSome
  decide (K.oldSize ≤ A.length) &&
    ((List.range K.oldSize).all fun s => (List.finRange 4).all fun c =>
      (K.back s c).isNone || ok ((A.getD s default).face c) c) &&
    (A.drop K.oldSize).all fun X => ok X.face₀ 0 && ok X.face₁ 1 && ok X.face₂ 2 && ok X.face₃ 3

theorem isClean_of_checkClean {A : Table} (h : K.checkClean A = true) : K.IsClean A := by
  simp only [checkClean, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at h
  obtain ⟨⟨hlen, hin⟩, hout⟩ := h
  refine ⟨hlen, fun s hs c hsome => ?_⟩
  have key : ∀ z, (z = (A.getD s default).face c) →
      (bif Nat.ble K.oldSize (z / 256) then true
        else (K.back (z / 256) (permOf (z % 256) c)).isSome) = true →
      (K.backFace (target A s c) (across A s c c)).isSome := fun z hz hok => by
    rw [target, across, ← hz, backFace]
    split_ifs with hu
    · rwa [Bool.cond_eq_ite, if_neg (by rw [Nat.ble_eq]; omega)] at hok
    · rfl
  refine key _ rfl ?_
  by_cases hso : s < K.oldSize
  · rw [backFace, if_pos hso] at hsome
    exact (hin s hso c (List.mem_finRange c)).resolve_left fun hn => by
      simp [Option.isNone_iff_eq_none.1 hn] at hsome
  · have hX : A.getD s default ∈ A.drop K.oldSize := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some,
        List.mem_drop_iff_getElem]
      exact ⟨s - K.oldSize, by omega, by congr 1; omega⟩
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hout _ hX
    fin_cases c
    exacts [h0, h1, h2, h3]

end Block

/-! ### Moves -/

/-- The candidate for undoing the starring of a tetrahedron. -/
def unstarBlock : Block where
  oldSize := 4
  newSize := 1
  pull := starBlock.back
  back := starBlock.pull
  inner _ _ := 0
  ideal A _ := ([0, 1, 2, 3].map fun a : Fin 4 =>
    if isIdeal A (if a = 0 then 1 else 0) a then 2 ^ a.val else 0).sum

/-- The candidate for undoing the cutting of two tetrahedra into three. -/
def threeTwoBlock : Block where
  oldSize := 3
  newSize := 2
  pull := twoThreeBlock.back
  back := twoThreeBlock.pull
  inner n _ := entry (1 - n) id
  ideal A n := ([0, 1, 2, 3].map fun a : Fin 4 =>
    if (if a = 3 then isIdeal A 0 (if n = 0 then 3 else 0)
      else isIdeal A (if a = 0 then 1 else 0) a) then 2 ^ a.val else 0).sum

/-- The inverse of a map of corners that has one. -/
def invOf (f : Fin 4 → Fin 4) (b : Fin 4) : Fin 4 :=
  if f 0 = b then 0 else if f 1 = b then 1 else if f 2 = b then 2 else 3

/-- The moves. -/
inductive Move
  /-- Exchange two tetrahedra. -/
  | exchange (i j : ℕ)
  /-- Move the corners of a tetrahedron by the map with the given code. -/
  | twist (i c : ℕ)
  /-- Star the first tetrahedron at its centre. -/
  | star
  /-- Undo a starring at the first four tetrahedra. -/
  | unstar
  /-- Cut the first two tetrahedra into three. -/
  | twoThree
  /-- Undo cutting two into three at the first three tetrahedra. -/
  | threeTwo

/-- The first two tetrahedra can be cut into three, as computed. -/
def checkPair (A : Table) : Bool :=
  twoThreeBlock.checkClean A && ((A.getD 0 default).face 3 == entry 1 id) &&
    ((A.getD 1 default).face 3 == entry 0 id)

/-- The table after a move, if it is allowed. -/
def Move.apply : Move → Table → Option Table
  | .exchange i j, A =>
    bif decide (i < A.length) && decide (j < A.length) then some (exchangeFast A i j) else none
  | .twist i c, A =>
    bif decide (i < A.length) &&
        decide (∀ b, invOf (permOf c) (permOf c b) = b ∧ permOf c (invOf (permOf c) b) = b)
    then some (twistFast A i (permOf c) (invOf (permOf c))) else none
  | .star, A => bif decide (1 ≤ A.length) then some (starBlock.rebuildFast A) else none
  | .twoThree, A => bif checkPair A then some (twoThreeBlock.rebuildFast A) else none
  | .unstar, A => forceTable (unstarBlock.rebuildFast A) fun A' =>
    bif decide (1 ≤ A'.length) && eqTable (starBlock.rebuildFast A') A then some A' else none
  | .threeTwo, A => forceTable (threeTwoBlock.rebuildFast A) fun A' =>
    bif checkPair A' && eqTable (twoThreeBlock.rebuildFast A') A then some A' else none

/-- The moves lead from one table to the other, as computed. -/
def checkMoves : List Move → Table → Table → Bool
  | [], A, B => eqTable A B
  | m :: ms, A, B =>
    match m.apply A with
    | none => false
    | some A' => forceTable A' fun A'' => checkMoves ms A'' B

/-- Starring is always allowed. -/
theorem isClean_starBlock {A : Table} (h : 1 ≤ A.length) : starBlock.IsClean A := by
  refine ⟨h, fun s _ c _ => ?_⟩
  unfold Block.backFace
  split_ifs <;> rfl

theorem isPyramidPair_of_checkPair {A : Table} (h : checkPair A = true) :
    IsPyramidPair A ∧ twoThreeBlock.IsClean A := by
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq] at h
  have hc := twoThreeBlock.isClean_of_checkClean h.1.1
  exact ⟨⟨hc.1, target_eq _ h.1.2, target_eq _ h.2, across_eq _ h.1.2, across_eq _ h.2⟩, hc⟩

/-- A move gives a homeomorphic glued space. -/
theorem Move.nonempty_homeomorph {m : Move} {A B : Table} (h : m.apply A = some B) :
    Nonempty (Space A ≃ₜ Space B) := by
  cases m <;> simp only [Move.apply, forceTable_eq, Bool.cond_eq_ite,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_iff] at h
  case exchange i j =>
    obtain ⟨⟨hi, hj⟩, rfl⟩ := h
    rw [exchangeFast_eq]
    exact nonempty_homeomorph_exchange hi hj
  case twist i c =>
    obtain ⟨⟨hi, hc⟩, rfl⟩ := h
    rw [twistFast_eq]
    exact nonempty_homeomorph_twist
      ⟨permOf c, invOf (permOf c), fun b => (hc b).1, fun b => (hc b).2⟩ hi
  case star =>
    obtain ⟨hl, rfl⟩ := h
    rw [Block.rebuildFast_eq]
    exact nonempty_homeomorph_starBlock (isClean_starBlock hl)
  case twoThree =>
    obtain ⟨hp, rfl⟩ := h
    rw [Block.rebuildFast_eq]
    exact nonempty_homeomorph_twoThreeBlock (isPyramidPair_of_checkPair hp).1
      (isPyramidPair_of_checkPair hp).2
  case unstar =>
    obtain ⟨⟨hl, he⟩, rfl⟩ := h
    have he' := eq_of_eqTable he
    rw [Block.rebuildFast_eq starBlock] at he'
    generalize unstarBlock.rebuildFast A = A' at hl he' ⊢
    subst he'
    exact (nonempty_homeomorph_starBlock (isClean_starBlock hl)).map Homeomorph.symm
  case threeTwo =>
    obtain ⟨⟨hp, he⟩, rfl⟩ := h
    have he' := eq_of_eqTable he
    rw [Block.rebuildFast_eq twoThreeBlock] at he'
    generalize threeTwoBlock.rebuildFast A = A' at hp he' ⊢
    subst he'
    exact (nonempty_homeomorph_twoThreeBlock (isPyramidPair_of_checkPair hp).1
      (isPyramidPair_of_checkPair hp).2).map Homeomorph.symm

/-- Tables joined by a checked list of moves have homeomorphic glued spaces. -/
theorem nonempty_homeomorph_of_checkMoves {ms : List Move} {A B : Table}
    (h : checkMoves ms A B = true) : Nonempty (Space A ≃ₜ Space B) := by
  induction ms generalizing A with
  | nil =>
    rw [eq_of_eqTable h]
    exact ⟨Homeomorph.refl _⟩
  | cons m ms ih =>
    rw [checkMoves] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · next A' hA' =>
      rw [forceTable_eq] at h
      obtain ⟨e⟩ := m.nonempty_homeomorph hA'
      obtain ⟨f⟩ := ih h
      exact ⟨e.trans f⟩

end Canon.GluedTetrahedra

end
