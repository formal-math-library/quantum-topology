import Canon.Other.Proofs.Lemmas.Combinatorics.CyclicPairs
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Moves

/-!
# Sheeted schemes

Suppose the sheets of the covering of a scheme lie as the vertices of a tree, and each side of a
polygon is put in a sheet, next sides in one sheet or in neighbouring ones. At each end of a side
there is a key, the point of the covering seen from the sheet of the side, with the colour of the
neighbour across it and the key seen from there. The glued sides are gates, in the sheet of their
partners, or chords, across which the sheet changes by their colour.

## Main definitions

* `Canon.PolygonScheme.Sheeting`, `Canon.PolygonScheme.IsSheeted`
* `Canon.PolygonScheme.IsLoopFree`: no reduced closed walk through gates;
* `Canon.PolygonScheme.CarriesPieces`: an isomorphism carries the marked sides.
-/

open Set

namespace Canon

namespace PolygonScheme

/-- Keys with their colours, and crossing from one to the other. -/
structure KeySpace (G K : Type*) [Group G] where
  /-- The colour seen at a key. -/
  col : K → G
  /-- The same point seen from across. -/
  cross : K → K
  cross_cross : ∀ k, cross (cross k) = k
  col_cross : ∀ k, col (cross k) = (col k)⁻¹

/-- Marked sides, and a sheet and two keys for every side. -/
structure Sheeting (α B G K : Type*) where
  /-- The marked sides. -/
  piece : B → α × Bool
  /-- The sheet of a side. -/
  sheet : α × Bool → G
  /-- The key at the start of a side. -/
  start : α × Bool → K
  /-- The key at the end of a side. -/
  fin : α × Bool → K

variable {ι ι' ι'' α α' α'' B G K : Type*} [Group G]

/-- The side is met in some polygon. -/
def Occurs (P : PolygonScheme ι α G) (a : α × Bool) : Prop :=
  ∃ i, a ∈ P.word i

/-- The weight of a side when the sheets of it and its partner are taken back to the first. -/
def relWeight (P : PolygonScheme ι α G) (D : Sheeting α B G K) (a : α × Bool) : G :=
  (D.sheet a)⁻¹ * P.weight a * D.sheet (flipSide a)

/-- A glued side between neighbouring sheets. -/
def IsChord (P : PolygonScheme ι α G) (D : Sheeting α B G K) (a : α × Bool) : Prop :=
  P.Occurs a ∧ P.Occurs (flipSide a) ∧ P.relWeight D a ≠ 1

/-- A glued side inside a sheet. -/
def IsGate (P : PolygonScheme ι α G) (D : Sheeting α B G K) (a : α × Bool) : Prop :=
  P.Occurs a ∧ P.Occurs (flipSide a) ∧ P.relWeight D a = 1

/-- A side whose successor is in another sheet. -/
def IsJump (P : PolygonScheme ι α G) (D : Sheeting α B G K) (a : α × Bool) : Prop :=
  ∃ i b, (a, b) ∈ (P.word i).zip ((P.word i).rotate 1) ∧ D.sheet a ≠ D.sheet b

/-- The laws of sheets and keys, with colours in `L`. -/
structure IsSheeted (P : PolygonScheme ι α G) (C : KeySpace G K) (L : Set G)
    (D : Sheeting α B G K) : Prop where
  one_notMem : (1 : G) ∉ L
  inv_mem : ∀ g ∈ L, g⁻¹ ∈ L
  two_le : ∀ i, 2 ≤ (P.word i).length
  nodup : ∀ i, (P.word i).Nodup
  eq_of_mem : ∀ i j a, a ∈ P.word i → a ∈ P.word j → i = j
  piece_injective : Function.Injective D.piece
  occurs_piece : ∀ b, P.Occurs (D.piece b)
  not_occurs_flip_piece : ∀ b, ¬ P.Occurs (flipSide (D.piece b))
  occurs_flip : ∀ a, P.Occurs a → a ∉ range D.piece → P.Occurs (flipSide a)
  step : ∀ i a b, (a, b) ∈ (P.word i).zip ((P.word i).rotate 1) →
    (D.sheet a = D.sheet b ∧ D.fin a = D.start b) ∨
      ((D.sheet a)⁻¹ * D.sheet b ∈ L ∧ C.col (D.fin a) = (D.sheet a)⁻¹ * D.sheet b ∧
        D.start b = C.cross (D.fin a))
  gate : ∀ a, P.IsGate D a → D.start (flipSide a) = D.fin a
  chord : ∀ a, P.IsChord D a → P.relWeight D a ∈ L ∧ C.col (D.start a) = P.relWeight D a ∧
    C.col (D.fin a) = P.relWeight D a ∧ D.start (flipSide a) = C.cross (D.fin a)
  start_injOn : InjOn D.start {a | P.IsChord D a}
  fin_injOn : InjOn D.fin {a | P.IsJump D a}
  start_ne_fin : ∀ a a', P.IsChord D a → P.IsJump D a' → D.start a ≠ D.fin a'
  start_ne_piece : ∀ b a, C.col (D.start (D.piece b)) ≠ 1 → P.IsChord D a →
    D.start a ≠ D.start (D.piece b)
  fin_ne_piece : ∀ b a, C.col (D.start (D.piece b)) ≠ 1 → P.IsJump D a →
    D.fin a ≠ D.start (D.piece b)
  connected : ∀ T : Set ι, T.Nonempty →
    (∀ i j a, i ∈ T → a ∈ P.word i → flipSide a ∈ P.word j → j ∈ T) → T = univ

/-- No reduced walk through gates returns to the sheet where it began. -/
def IsLoopFree (P : PolygonScheme ι α G) (D : Sheeting α B G K) : Prop :=
  ∀ (l : List (α × Bool)) (hl : l ≠ []), (∀ a ∈ l, P.IsGate D a) →
    l.IsChain (fun a b => D.sheet (flipSide a) = D.sheet b ∧ b ≠ flipSide a) →
      D.sheet (flipSide (l.getLast hl)) ≠ D.sheet (l.head hl)

/-- The sheeting has the same sheets and keys on the marked sides. -/
structure SameMarks (D : Sheeting α B G K) (D' : Sheeting α' B G K) : Prop where
  sheet : ∀ b, D'.sheet (D'.piece b) = D.sheet (D.piece b)
  start : ∀ b, D'.start (D'.piece b) = D.start (D.piece b)
  fin : ∀ b, D'.fin (D'.piece b) = D.fin (D.piece b)

/-- The marked sides go to the marked sides, each to the sheet of `g`. -/
def CarriesPieces {P : PolygonScheme ι α G} {Q : PolygonScheme ι' α' G} (E : Iso P Q)
    (p : B → α × Bool) (p' : B → α' × Bool) (g : B → G) : Prop :=
  ∀ b i k, P.IsSide i k (p b) → ∃ i' k', Q.IsSide i' k' (p' b) ∧ E.Carries i k i' k' (g b) id

theorem CarriesPieces.trans {P : PolygonScheme ι α G} {Q : PolygonScheme ι' α' G}
    {R : PolygonScheme ι'' α'' G} {E : Iso P Q} {E' : Iso Q R} {p : B → α × Bool}
    {p' : B → α' × Bool} {p'' : B → α'' × Bool} {g g' : B → G}
    (h : CarriesPieces E p p' g) (h' : CarriesPieces E' p' p'' g') :
    CarriesPieces (E.trans E') p p'' (g * g') := fun b i k hk => by
  obtain ⟨i', k', hk', e⟩ := h b i k hk
  obtain ⟨i'', k'', hk'', e'⟩ := h' b i' k' hk'
  exact ⟨i'', k'', hk'', e.trans e' (mapsTo_id _)⟩

variable {P : PolygonScheme ι α G} {C : KeySpace G K} {L : Set G} {D : Sheeting α B G K}

theorem relWeight_flipSide (P : PolygonScheme ι α G) (D : Sheeting α B G K) (a : α × Bool) :
    P.relWeight D (flipSide a) = (P.relWeight D a)⁻¹ := by
  simp [relWeight, mul_assoc]

theorem IsChord.flip {a : α × Bool} (h : P.IsChord D a) : P.IsChord D (flipSide a) :=
  ⟨h.2.1, (flipSide_flipSide a).symm ▸ h.1, by simpa [relWeight_flipSide] using h.2.2⟩

theorem IsGate.flip {a : α × Bool} (h : P.IsGate D a) : P.IsGate D (flipSide a) :=
  ⟨h.2.1, (flipSide_flipSide a).symm ▸ h.1, by simp [relWeight_flipSide, h.2.2]⟩

omit [Group G] in
theorem Occurs.of_mem {i : ι} {a : α × Bool} (h : a ∈ P.word i) : P.Occurs a :=
  ⟨i, h⟩

/-- A side that is no marked side is glued. -/
theorem IsSheeted.isGate_or_isChord (hP : P.IsSheeted C L D) {a : α × Bool} (ha : P.Occurs a)
    (hp : a ∉ range D.piece) : P.IsGate D a ∨ P.IsChord D a :=
  (em (P.relWeight D a = 1)).imp (fun h => ⟨ha, hP.occurs_flip a ha hp, h⟩)
    fun h => ⟨ha, hP.occurs_flip a ha hp, h⟩

/-- The same polygons read from other places. -/
theorem IsSheeted.of_isRotated (hP : P.IsSheeted C L D) {Q : PolygonScheme ι α G}
    (hw : ∀ i, P.word i ~r Q.word i) (hs : Q.shift = P.shift) : Q.IsSheeted C L D := by
  have hm : ∀ i a, a ∈ Q.word i ↔ a ∈ P.word i := fun i a => (hw i).perm.mem_iff.symm
  have hz : ∀ i x, x ∈ (Q.word i).zip ((Q.word i).rotate 1) ↔
      x ∈ (P.word i).zip ((P.word i).rotate 1) :=
    fun i x => (perm_zip_rotate_one (hw i)).mem_iff.symm
  have ho : Q.Occurs = P.Occurs := funext fun a => propext (exists_congr fun i => hm i a)
  have hW : Q.relWeight D = P.relWeight D := funext fun a => by simp [relWeight, weight, hs]
  have hc : Q.IsChord D = P.IsChord D := funext fun a => by simp [IsChord, ho, hW]
  have hg : Q.IsGate D = P.IsGate D := funext fun a => by simp [IsGate, ho, hW]
  have hj : Q.IsJump D = P.IsJump D := funext fun a => by simp [IsJump, hz]
  exact
    { one_notMem := hP.one_notMem
      inv_mem := hP.inv_mem
      two_le := fun i => (hw i).perm.length_eq ▸ hP.two_le i
      nodup := fun i => (hw i).perm.nodup_iff.1 (hP.nodup i)
      eq_of_mem := fun i j a ha hb => hP.eq_of_mem i j a ((hm i a).1 ha) ((hm j a).1 hb)
      piece_injective := hP.piece_injective
      occurs_piece := fun b => ho ▸ hP.occurs_piece b
      not_occurs_flip_piece := fun b => ho ▸ hP.not_occurs_flip_piece b
      occurs_flip := ho ▸ hP.occurs_flip
      step := fun i a b h => hP.step i a b ((hz i _).1 h)
      gate := hg ▸ hP.gate
      chord := by rw [hc, hW]; exact hP.chord
      start_injOn := hc ▸ hP.start_injOn
      fin_injOn := hj ▸ hP.fin_injOn
      start_ne_fin := hc ▸ hj ▸ hP.start_ne_fin
      start_ne_piece := hc ▸ hP.start_ne_piece
      fin_ne_piece := hj ▸ hP.fin_ne_piece
      connected := fun T hT h => hP.connected T hT fun i j a hi ha hb =>
        h i j a hi ((hm i a).2 ha) ((hm j _).2 hb) }

theorem IsLoopFree.of_isRotated (hP : P.IsLoopFree D) {Q : PolygonScheme ι α G}
    (hw : ∀ i, P.word i ~r Q.word i) (hs : Q.shift = P.shift) : Q.IsLoopFree D := by
  intro l hl hg
  refine hP l hl fun a ha => ?_
  simpa [IsGate, Occurs, relWeight, weight, hs, (hw _).perm.mem_iff] using hg a ha

/-- Reading the polygons from other places, as an isomorphism. -/
theorem exists_iso_carriesPieces_of_isRotated {Q : PolygonScheme ι α G} (hne : ∀ i, P.word i ≠ [])
    (hw : ∀ i, P.word i ~r Q.word i) (hs : Q.shift = P.shift) (p : B → α × Bool) :
    ∃ E : Iso P Q, CarriesPieces E p p 1 := by
  choose r hr using hw
  obtain ⟨E, hE⟩ := exists_iso_of_sides (P := P) (Q := Q) (Equiv.refl ι) id
    (fun _ => rfl) Function.injective_id (fun _ => 1) r (fun _ => id) hne (fun i => by simp [hr i])
    (fun _ => ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ a _ _ => by simp [weight, hs])
  refine ⟨E, fun b i k hk => ?_⟩
  obtain ⟨k', hk', e⟩ := hE i k _ hk
  exact ⟨i, k', hk', e⟩

end PolygonScheme

end Canon
