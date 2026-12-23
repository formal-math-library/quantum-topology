import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.ProductCells
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CylinderDecomposition

/-!
# The glued sides of a prism

In the flattened prism over a polygon every bottom side is glued to the rectangle over it, every
top side to the opposite side of that rectangle, and every rectangle along its end to the next
rectangle, the last to the first.
-/

noncomputable section

namespace Canon.TuraevViro

namespace SphereFlattening

universe t s

variable {κ : Type t} {O : Type s} {word : O → List (TangleEnd κ)}

/-- Reading with an equal list moves no free side. -/
theorem freeSides_reindex {L L' : List (TangleEnd κ)} (h : L = L') (N : SphereFlattening word L) :
    (N.reindex h).freeSides = N.freeSides := by
  subst h; rfl

/-- Reading with an equal list glues nothing. -/
theorem gluedSides_reindex {L L' : List (TangleEnd κ)} (h : L = L')
    (N : SphereFlattening word L) : (N.reindex h).gluedSides = N.gluedSides := by
  subst h; rfl

/-- Closing nested sides glues the outer ones pairwise and leaves the others free. -/
theorem closeNested_sides : ∀ (L l r : List (TangleEnd κ))
    (N : SphereFlattening word (l ++ (L ++ (reverseEnds L ++ r)))) {A B C D : List (ℕ × ℕ)},
    A.length = l.length → B.length = L.length → C.length = L.length →
    N.freeSides = A ++ (B ++ (C ++ D)) →
    (closeNested L l r N).freeSides = A ++ D ∧
      ∀ x, x ∈ (closeNested L l r N).gluedSides ↔ x ∈ N.gluedSides ∨ x ∈ B.zip C.reverse
  | [], l, r, N, A, B, C, D, _, hB, hC, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero hB
    obtain rfl := List.eq_nil_of_length_eq_zero hC
    refine ⟨h.trans (by simp), fun x => ?_⟩
    simp only [List.zip_nil_left, List.not_mem_nil, or_false]
    exact Iff.rfl
  | a :: L, l, r, N, A, B, C, D, hA, hB, hC, h => by
    obtain ⟨b, B, rfl⟩ := List.exists_cons_of_length_eq_add_one hB
    obtain ⟨C, c, rfl⟩ : ∃ C' c, C = C' ++ [c] :=
      ⟨C.dropLast, C.getLast (List.ne_nil_of_length_eq_add_one hC),
        (List.dropLast_append_getLast _).symm⟩
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.add_right_cancel_iff,
      zero_add] at hB hC
    obtain ⟨hf, hg⟩ := closeNested_sides L (l ++ [a]) (a.flip :: r)
        (reindex (by simp [reverseEnds]) N)
      (A := A ++ [b]) (B := B) (C := C) (D := c :: D) (by simp [hA]) hB hC
      ((freeSides_reindex _ N).trans (by simp [h]))
    constructor
    · simp only [closeNested, freeSides]
      erw [freeSides_reindex, hf]
      rw [← hA]
      simp [List.drop_append, List.drop_eq_nil_of_le]
    · intro x
      simp only [closeNested, gluedSides, List.mem_append]
      erw [gluedSides_reindex, freeSides_reindex, hg, hf, gluedSides_reindex]
      rw [← hA]
      simp [List.drop_append, List.drop_eq_nil_of_le, List.reverse_append]
      tauto

end SphereFlattening

open SphereFlattening

variable (G : PolygonGluing)

/-- A reversed word is as long as the word. -/
theorem length_reverseEnds {α : Type*} : ∀ L : List (TangleEnd α), (reverseEnds L).length = L.length
  | [] => rfl
  | a :: L => by simp [reverseEnds, length_reverseEnds L]

/-- The side at position `i` (bottom, up, top, down) of the rectangle put in as polygon number
`m` next to the side `d`. -/
def rectangleSide (m : ℕ) (d : G.Edge × Bool) (i : ℕ) : ℕ × ℕ :=
  (m, (i + rectangleShift G d) % 4)

/-- The sides at one position of the rectangles next to a run of sides. -/
def rectangleSides (m : ℕ) (L : List (G.Edge × Bool)) (i : ℕ) : List (ℕ × ℕ) :=
  (L.zipIdx m).map fun a => rectangleSide G a.2 a.1 i

@[simp]
theorem rectangleSides_nil (m i : ℕ) : rectangleSides G m [] i = [] :=
  rfl

@[simp]
theorem rectangleSides_cons (m i : ℕ) (d : G.Edge × Bool) (L : List (G.Edge × Bool)) :
    rectangleSides G m (d :: L) i = rectangleSide G m d i :: rectangleSides G (m + 1) L i :=
  rfl

@[simp]
theorem length_rectangleSides (m i : ℕ) (L : List (G.Edge × Bool)) :
    (rectangleSides G m L i).length = L.length := by
  simp [rectangleSides]

@[simp]
theorem getElem_rectangleSides {m i k : ℕ} {L : List (G.Edge × Bool)}
    (h : k < (rectangleSides G m L i).length) :
    (rectangleSides G m L i)[k] =
      rectangleSide G (m + k) (L[k]'(by simpa using h)) i := by
  simp [rectangleSides, List.getElem_zipIdx]

/-- A covered side is glued to the bottom of its rectangle and leaves the three other sides. -/
theorem coverSide_sides (d : G.Edge × Bool) (l r : List (TangleEnd (ProductEdge G)))
    (N : SphereFlattening (boundaryWord G G (rectangle G)) (l ++ ([bottomEnd G d] ++ r)))
    {A C : List (ℕ × ℕ)} {b : ℕ × ℕ} (hA : A.length = l.length)
    (h : N.freeSides = A ++ b :: C) :
    (coverSide G d l r N).freeSides = A ++ (rectangleSide G N.polygons.length d 1 ::
        rectangleSide G N.polygons.length d 2 :: rectangleSide G N.polygons.length d 3 :: C) ∧
      (coverSide G d l r N).gluedSides =
        N.gluedSides ++ [(b, rectangleSide G N.polygons.length d 0)] := by
  have hlen : (boundaryWord G G (rectangle G) (rectangleAt G d)).length = 4 := by
    obtain ⟨e, _ | _⟩ := d <;> rfl
  unfold coverSide
  constructor
  · erw [SphereFlattening.freeSides, freeSides_reindex, SphereFlattening.freeSides,
      freeSides_reindex, polygons_reindex]
    rw [h, hlen, List.length_append, List.length_singleton, ← hA]
    simp [List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le,
        List.range_succ, rectangleSide]
  · erw [SphereFlattening.gluedSides, gluedSides_reindex, freeSides_reindex,
      SphereFlattening.gluedSides, SphereFlattening.freeSides, gluedSides_reindex,
      freeSides_reindex, polygons_reindex]
    rw [h, hlen, List.length_append, List.length_singleton, ← hA]
    simp [List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le,
        List.range_succ, rectangleSide]

/-- A run of covered sides: each bottom side is glued to its rectangle and each rectangle to the
next one. -/
theorem coverSides_sides : ∀ (d : G.Edge × Bool) (L : List (G.Edge × Bool)) (hc)
    (l r : List (TangleEnd (ProductEdge G)))
    (N : SphereFlattening (boundaryWord G G (rectangle G))
      (l ++ ((d :: L).map (bottomEnd G) ++ r))) {A B C : List (ℕ × ℕ)},
    A.length = l.length → B.length = (d :: L).length → N.freeSides = A ++ (B ++ C) →
    (coverSides G d L hc l r N).freeSides =
        A ++ (rectangleSide G N.polygons.length d 1 ::
          rectangleSides G N.polygons.length (d :: L) 2 ++
          rectangleSide G (N.polygons.length + L.length)
            ((d :: L).getLast (List.cons_ne_nil d L)) 3 :: C) ∧
      ∀ x, x ∈ (coverSides G d L hc l r N).gluedSides ↔ x ∈ N.gluedSides ∨
        x ∈ B.zip (rectangleSides G N.polygons.length (d :: L) 0) ∨
        x ∈ (rectangleSides G N.polygons.length (d :: L) 3).zip
          (rectangleSides G (N.polygons.length + 1) L 1)
  | d, [], hc, l, r, N, A, B, C, hA, hB, h => by
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hB
    obtain ⟨hf, hg⟩ := coverSide_sides G d l r (reindex (by simp) N) (b := b) hA
      ((freeSides_reindex _ N).trans h)
    erw [polygons_reindex] at hf hg
    constructor
    · unfold coverSides
      erw [freeSides_reindex, hf]
      simp
    · intro x
      unfold coverSides
      erw [gluedSides_reindex, hg, gluedSides_reindex]
      simp
  | d, d₂ :: L, hc, l, r, N, A, B, C, hA, hB, h => by
    obtain ⟨b, B, rfl⟩ := List.exists_cons_of_length_eq_add_one hB
    have hB : B.length = (d₂ :: L).length := Nat.succ.inj hB
    obtain ⟨hf, hg⟩ := coverSide_sides G d l ((d₂ :: L).map (bottomEnd G) ++ r)
      (reindex (by simp) N) (b := b) hA ((freeSides_reindex _ N).trans h)
    erw [polygons_reindex] at hf hg
    rw [gluedSides_reindex] at hg
    set m := N.polygons.length with hm
    set N₁ := coverSide G d l ((d₂ :: L).map (bottomEnd G) ++ r) (reindex (by simp) N) with hN₁
    have hp : N₁.polygons.length = m + 1 := by
      rw [hN₁, polygons_coverSide, List.length_cons]
      erw [polygons_reindex]
    obtain ⟨hf', hg'⟩ := coverSides_sides d₂ L (List.isChain_cons_cons.1 hc).2
      (l ++ [upEnd G d, topEnd G d, downEnd G d]) r (reindex (by simp) N₁)
      (A := A ++ [rectangleSide G m d 1, rectangleSide G m d 2, rectangleSide G m d 3])
      (B := B) (C := C) (by simp [hA]) hB
      ((freeSides_reindex _ N₁).trans (by rw [hf]; simp))
    simp only [polygons_reindex, hp, gluedSides_reindex] at hf' hg'
    constructor
    · unfold coverSides
      erw [freeSides_reindex, SphereFlattening.freeSides, freeSides_reindex, hf']
      rw [List.length_append, ← hA]
      simp [List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le,
        List.getLast_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · intro x
      unfold coverSides
      erw [gluedSides_reindex, SphereFlattening.gluedSides, List.mem_append, gluedSides_reindex,
        freeSides_reindex, hg', hf']
      rw [List.length_append, ← hA, hg]
      simp [List.drop_append, List.drop_eq_nil_of_le,
        Nat.add_assoc]
      tauto

/-- The pairs of sides that meet in the prism over a polygon, by the number `j` of the side of
the polygon below. -/
def PrismGlued (p : G.Face) (x : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∃ (j : ℕ) (hj : j < G.numSides p),
    x = ((0, j), rectangleSide G (1 + j) (G.side ⟨p, ⟨j, hj⟩⟩) 0) ∨
      x = (rectangleSide G (1 + j) (G.side ⟨p, ⟨j, hj⟩⟩) 2,
        (G.numSides p + 1, G.numSides p - 1 - j)) ∨
      (∃ hj' : j + 1 < G.numSides p, x = (rectangleSide G (1 + j) (G.side ⟨p, ⟨j, hj⟩⟩) 3,
        rectangleSide G (2 + j) (G.side ⟨p, ⟨j + 1, hj'⟩⟩) 1)) ∨
      (j + 1 = G.numSides p ∧ x = (rectangleSide G 1 (G.side ⟨p, ⟨0, G.numSides_pos p⟩⟩) 1,
        rectangleSide G (1 + j) (G.side ⟨p, ⟨j, hj⟩⟩) 3))

/-- The glued sides of a prism are exactly those pairs. -/
theorem mem_gluedSides_prism (p : G.Face) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    x ∈ (prism G p).gluedSides ↔ PrismGlued G p x := by
  unfold prism
  split
  · next hL => exact absurd hL (polygonSides_ne_nil G p)
  · next d L hL =>
    have hlist : d :: L = List.ofFn fun i => G.side ⟨p, i⟩ := hL.symm.trans (polygonSides_eq G p)
    have hn : L.length + 1 = G.numSides p := by
      simpa using congrArg List.length hlist
    have hk : ∀ (k : ℕ) (hk : k < L.length + 1),
        (d :: L)[k] = G.side ⟨p, ⟨k, hn ▸ hk⟩⟩ := fun k hk => by
      rw [List.getElem_of_eq hlist, List.getElem_ofFn]
    have hbot : (boundaryWord G G (rectangle G) (.inl (.inl p))).length = L.length + 1 := by
      change ((polygonSides G p).map _).length = _
      simp [hL]
    have htop : (boundaryWord G G (rectangle G) (.inr (.inr p))).length = L.length + 1 := by
      change (reverseEnds ((polygonSides G p).map fun a => (Sum.inr a.1, a.2))).length = _
      rw [length_reverseEnds, List.length_map, hL, List.length_cons]
    set N₀ : SphereFlattening (boundaryWord G G (rectangle G))
        ([] ++ ((d :: L).map (bottomEnd G) ++ [])) :=
      reindex (by simp [boundaryWord, bottomSides, hL]) (.polygon [] [] .empty (.inl (.inl p)) 0)
    have h₀ : N₀.freeSides = (List.range (L.length + 1)).map fun j => (0, j) := by
      erw [freeSides_reindex, SphereFlattening.freeSides]
      simp only [SphereFlattening.freeSides, SphereFlattening.polygons, hbot]
      refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.take_nil, List.drop_nil,
        List.nil_append, List.append_nil, List.length_nil, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by simpa using h₂)]
    obtain ⟨hf, hg⟩ := coverSides_sides G d L (hL ▸ isChain_polygonSides G p) [] [] N₀ (A := [])
      (B := N₀.freeSides) (C := []) rfl (by simp [h₀]) (by simp)
    have hg₀ : N₀.gluedSides = [] := by erw [gluedSides_reindex]; rfl
    have hp₀ : N₀.polygons.length = 1 := by erw [polygons_reindex]; rfl
    simp only [hp₀, hg₀, h₀, List.not_mem_nil, false_or, List.nil_append] at hf hg
    erw [SphereFlattening.gluedSides, gluedSides_reindex, freeSides_reindex]
    set T := (List.range (L.length + 1)).map fun j => (L.length + 2, j) with hT
    have key := fun N h => closeNested_sides (word := boundaryWord G G (rectangle G))
      ((d :: L).map (topEnd G)) [upEnd G d]
      [(upEnd G d).flip] N (A := [rectangleSide G 1 d 1])
      (B := rectangleSides G 1 (d :: L) 2) (C := T)
      (D := [rectangleSide G (1 + L.length) ((d :: L).getLast (List.cons_ne_nil d L)) 3])
      rfl (by simp) (by simp [hT]) h
    erw [List.mem_append, (key _ ?free).2, (key _ ?free).1, gluedSides_reindex,
      SphereFlattening.gluedSides, gluedSides_reindex, hg]
    case free =>
      erw [freeSides_reindex, SphereFlattening.freeSides, freeSides_reindex, polygons_reindex]
      rw [hf, htop]
      erw [polygons_coverSides]
      have hm : (List.range (L.length + 1)).map
            (fun j => (L.length + 1 + 1, (j + 0) % (L.length + 1))) = T :=
        List.map_congr_left fun j hj => by simp [Nat.mod_eq_of_lt (List.mem_range.1 hj)]
      simp only [List.length_append, hp₀, List.length_reverse, List.length_map, List.length_cons,
        hm]
      simp
    have hlast : (d :: L).getLast (List.cons_ne_nil d L) =
        G.side ⟨p, ⟨L.length, by omega⟩⟩ := by
      simp only [List.getLast_eq_getElem, List.length_cons, Nat.add_sub_cancel]
      exact hk _ (by omega)
    have hd : d = G.side ⟨p, ⟨0, G.numSides_pos p⟩⟩ := hk 0 (by omega)
    simp only [List.length_nil, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.singleton_append, List.drop_succ_cons, List.zip_cons_cons, List.zip_nil_left,
      List.mem_singleton, hlast]
    simp only [PrismGlued, List.mem_iff_getElem, List.length_zip, List.getElem_zip,
      List.length_map, List.length_range, List.length_reverse, length_rectangleSides,
      List.length_cons, List.getElem_reverse, hT, List.getElem_map, List.getElem_range,
      getElem_rectangleSides]
    constructor
    · rintro (((⟨k, hk', rfl⟩ | ⟨k, hk', rfl⟩) | ⟨k, hk', rfl⟩) | rfl)
      · exact ⟨k, by omega, Or.inl (by rw [hk k (by omega)])⟩
      · exact ⟨k, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by
          rw [hk k (by omega), show L[k]'(by omega) = (d :: L)[k + 1]'(by simp; omega) from rfl,
            hk (k + 1) (by omega)]⟩))⟩
      · refine ⟨k, by omega, Or.inr (Or.inl ?_)⟩
        rw [hk k (by omega)]
        simp only [Prod.mk.injEq, true_and]
        omega
      · exact ⟨L.length, by omega, Or.inr (Or.inr (Or.inr ⟨hn, by rw [← hd]⟩))⟩
    · rintro ⟨j, hj, rfl | rfl | ⟨hj', rfl⟩ | ⟨hj', rfl⟩⟩
      · exact Or.inl (Or.inl (Or.inl ⟨j, by omega, by rw [hk j (by omega)]⟩))
      · refine Or.inl (Or.inr ⟨j, by omega, ?_⟩)
        rw [hk j (by omega)]
        simp only [Prod.mk.injEq, true_and]
        omega
      · exact Or.inl (Or.inl (Or.inr ⟨j, by omega, by
          rw [hk j (by omega), show L[j]'(by omega) = (d :: L)[j + 1]'(by simp; omega) from rfl,
            hk (j + 1) (by omega)]⟩))
      · obtain rfl : j = L.length := by omega
        exact Or.inr (by rw [← hd])

end Canon.TuraevViro
