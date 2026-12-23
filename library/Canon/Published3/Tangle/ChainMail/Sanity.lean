import Canon.Lemmas.Links3.Tangle.ChainMailLinking
import Canon.Published3.Tangle.ChainMail

/-!
# Tests for the chain mail of a triangulation

* The tetrahedral tangle of a tetrahedron has the ends of its sides, and glued sides have dual ends.
* Every closed oriented triangulation, with any colours of its edges and faces, has a chain mail.
* Every face has a circle of its colour.
* All chain mails of a triangulation have the same number of minima, and up to a multiple of nine
  the same number of crossings.  The empty diagram is no chain mail of a triangulation with a
  tetrahedron.
* The circles of the faces have framing zero and are pairwise unlinked.  The circle of a face is
  linked with the circles of its edges, as in a chain mail in space.
-/

namespace Published3.ChainMailSanity

open Diagram.Layered SlicedTangle QuantumTeichmuller ChainMail

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} (X : OrderedTriangulation)
  (e : X.Edge → I) (d : X.Face → I)

/-- The tetrahedral tangle of a tetrahedron has the ends of its sides. -/
theorem isPath_tetrahedronWord (t : X.Tet) : IsPath TangleEnd.flip bot top []
    (tetrahedronWord X e t) ((sides X t).flatMap (sideEnds X e)) := by
  have hs (i : Fin 4) : X.sideSign (t, i) = (-1) ^ (i : ℕ) * X.sign t := rfl
  rcases Int.units_eq_one_or (X.sign t) with h | h
  · have e2 : (sides X t).flatMap (sideEnds X e) = _ :=
      congrArg (List.flatMap (sideEnds X e)) (if_pos h)
    have s2 : X.sideSign (t, 2) = 1 := by rw [hs, h]; rfl
    have s1 : X.sideSign (t, 1) ≠ 1 := by rw [hs, h]; decide
    have s3 : X.sideSign (t, 3) ≠ 1 := by rw [hs, h]; decide
    have s0 : X.sideSign (t, 0) = 1 := by rw [hs, h]; rfl
    rw [tetrahedronWord, if_pos h, e2]
    simp only [List.flatMap_cons, List.flatMap_nil, sideEnds, if_pos s2, if_neg s1, if_neg s3,
      if_pos s0]
    exact (tetrahedral _ _ _ _ _ _).2
  · have h' : X.sign t ≠ 1 := by rw [h]; decide
    have e2 : (sides X t).flatMap (sideEnds X e) = _ :=
      congrArg (List.flatMap (sideEnds X e)) (if_neg h')
    have s2 : X.sideSign (t, 2) ≠ 1 := by rw [hs, h]; decide
    have s1 : X.sideSign (t, 1) = 1 := by rw [hs, h]; rfl
    have s3 : X.sideSign (t, 3) = 1 := by rw [hs, h]; rfl
    have s0 : X.sideSign (t, 0) ≠ 1 := by rw [hs, h]; decide
    rw [tetrahedronWord, if_neg h', e2]
    simp only [List.flatMap_cons, List.flatMap_nil, sideEnds, if_neg s2, if_pos s1, if_pos s3,
      if_neg s0]
    exact (tetrahedral _ _ _ _ _ _).2

/-- The tetrahedral tangles side by side have the ends of all sides. -/
theorem isPath_tetrahedraWord (ts : List X.Tet) : IsPath TangleEnd.flip bot top []
    (tetrahedraWord X e ts) ((ts.flatMap (sides X)).flatMap (sideEnds X e)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := isPath_append (isPath_tetrahedronWord (bot := bot) (top := top) X e t)
      (by simpa using isPath_whisker ((sides X t).flatMap (sideEnds X e)) [] ih)
    simpa [tetrahedraWord] using h

/-- The upper ends of the diagrams on the way are those of the bundles. -/
theorem isPath_of_bundleStep {β : Type*} {ends : β → List (TangleEnd I)}
    {P Q : List β × List (SimpleTangle I K)} (h : Relation.ReflTransGen (BundleStep ends) P Q)
    (hP : IsPath TangleEnd.flip bot top [] P.2 (P.1.flatMap ends)) :
    IsPath TangleEnd.flip bot top [] Q.2 (Q.1.flatMap ends) := by
  induction h with
  | refl => exact hP
  | tail _ h ih =>
    obtain ⟨L, R, x, y, over, h1, rfl⟩ := h
    rw [h1] at ih
    have h2 := isPath_whisker (L.flatMap ends) (R.flatMap ends)
      (isPath_crossingWord (bot := bot) (top := top) over (ends x) (ends y))
    have h3 := isPath_append ih (by simpa using h2)
    simpa using h3

/-- Glued sides have dual rows of ends. -/
theorem sideEnds_partner {s : X.Tet × Fin 4} (h : X.partner s ≠ s) (hs : X.sideSign s = 1) :
    sideEnds X e (X.partner s) = dualEnds (sideEnds X e s) := by
  have hs' : X.sideSign (X.partner s) ≠ 1 := by
    rw [show X.sideSign (X.partner s) = _ from X.sign_partner s h,
      show (-1) ^ (s.2 : ℕ) * X.sign s.1 = 1 from hs]
    decide
  have he (j k : Fin 3) (hjk : j ≠ k) : edgeColour X e (X.partner s).1
      ((X.partner s).2.succAbove j) ((X.partner s).2.succAbove k)
        (Fin.succAbove_right_injective.ne hjk) =
      edgeColour X e s.1 (s.2.succAbove j) (s.2.succAbove k)
        (Fin.succAbove_right_injective.ne hjk) :=
    congrArg e (Quot.sound ⟨s.2, j, k, h, rfl, rfl, rfl⟩ : X.edge s.1 _ = X.edge _ _).symm
  simp only [sideEnds, if_neg hs', if_pos hs]
  rw [he 1 2 (by decide), he 0 1 (by decide), he 0 2 (by decide)]

/-- The closed faces lead to the empty row. -/
theorem isPath_facesWord (hX : X.IsClosed) (ss : List (X.Tet × Fin 4))
    (hs : ∀ s ∈ ss, X.sideSign s = 1) : IsPath TangleEnd.flip bot top
      (ss.flatMap fun s => sideEnds X e s ++ sideEnds X e (X.partner s))
      (facesWord X e d ss) [] := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 := isPath_whisker [] (sideEnds X e (X.partner s)) (isPath_encirclingWord (bot := bot)
      (top := top) true (sideEnds X e s) (d (X.face s.1 s.2)))
    have h2 := isPath_capsWord (bot := bot) (top := top) (sideEnds X e (X.partner s))
    rw [sideEnds_partner X e (hX s) (hs s (by simp))] at h1 h2
    rw [dualEnds_dualEnds] at h2
    have h3 := isPath_append (isPath_whisker [] (ss.flatMap fun s => sideEnds X e s ++
      sideEnds X e (X.partner s)) (isPath_append h1 h2)) (ih fun s h => hs s (by simp [h]))
    rw [facesWord, faceWord, sideEnds_partner X e (hX s) (hs s (by simp))]
    simpa [sideEnds_partner X e (hX s) (hs s (by simp))] using h3

/-- A step is possible also if there is a further bundle on the left. -/
theorem exists_cons_of_bundleStep {β : Type*} {ends : β → List (TangleEnd I)}
    {P Q : List β × List (SimpleTangle I K)} (h : Relation.ReflTransGen (BundleStep ends) P Q)
    (x : β) (w : List (SimpleTangle I K)) :
    ∃ w', Relation.ReflTransGen (BundleStep ends) (x :: P.1, w) (x :: Q.1, w') := by
  induction h with
  | refl => exact ⟨w, .refl⟩
  | tail _ h ih =>
    obtain ⟨w', h'⟩ := ih
    obtain ⟨L, R, y, z, over, h1, rfl⟩ := h
    exact ⟨_, h'.tail ⟨x :: L, R, y, z, over, congrArg (x :: ·) h1, rfl⟩⟩

/-- Bundles are brought into every order. -/
theorem exists_bundleStep {β : Type*} (ends : β → List (TangleEnd I)) {L L' : List β}
    (h : L.Perm L') (w : List (SimpleTangle I K)) :
    ∃ w', Relation.ReflTransGen (BundleStep ends) (L, w) (L', w') := by
  induction h generalizing w with
  | nil => exact ⟨w, .refl⟩
  | cons x h ih =>
    obtain ⟨w', h'⟩ := ih w
    exact exists_cons_of_bundleStep h' x w
  | swap x y L => exact ⟨_, .single ⟨[], L, y, x, true, rfl, rfl⟩⟩
  | trans h h' ih ih' =>
    obtain ⟨w', h1⟩ := ih w
    obtain ⟨w'', h2⟩ := ih' w'
    exact ⟨w'', h1.trans h2⟩

/-- The sides of a tetrahedron, each once. -/
theorem mem_sides (t : X.Tet) : (sides X t).Nodup ∧ ∀ s, s ∈ sides X t ↔ s.1 = t := by
  have h : ∀ l : List (Fin 4), l.Nodup → (∀ i, i ∈ l) →
      (l.map (Prod.mk t)).Nodup ∧ ∀ s, s ∈ l.map (Prod.mk t) ↔ s.1 = t := fun l h h' =>
    ⟨h.map fun i j h => (Prod.mk.inj h).2, fun s => by
      rw [List.mem_map]
      exact ⟨fun ⟨i, _, hi⟩ => hi ▸ rfl, fun hs => ⟨s.2, h' _, hs ▸ rfl⟩⟩⟩
  rw [sides]
  split_ifs
  · exact h [2, 1, 3, 0] (by decide) (by decide)
  · exact h [2, 0, 3, 1] (by decide) (by decide)

/-- The side glued to a positive side is negative, and the other way round. -/
theorem sideSign_partner (hX : X.IsClosed) (s : X.Tet × Fin 4) :
    X.sideSign (X.partner s) = 1 ↔ X.sideSign s ≠ 1 := by
  rw [show X.sideSign (X.partner s) = -X.sideSign s from X.sign_partner s (hX s)]
  rcases Int.units_eq_one_or (X.sideSign s) with h | h <;> simp [h]

/-- **Every closed oriented triangulation has a chain mail**, for any colours. -/
theorem exists_isChainMail (hX : X.IsClosed) :
    ∃ D : SlicedTangle bot top [] [], IsChainMail X e d D := by
  classical
  let ts : List X.Tet := Finset.univ.toList
  let ss : List (X.Tet × Fin 4) := (Finset.univ.filter fun s => X.sideSign s = 1).toList
  have hss (s : X.Tet × Fin 4) : s ∈ ss ↔ X.sideSign s = 1 := by simp [ss]
  have hperm : (ts.flatMap (sides X)).Perm (ss.flatMap fun s => [s, X.partner s]) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2 ⟨fun t _ => (mem_sides X t).1, ?_⟩)
      (List.nodup_flatMap.2 ⟨fun s _ => by simpa using (hX s).symm, ?_⟩)).2
        fun s => iff_of_true ?_ ?_
    · exact (Finset.nodup_toList _).imp fun {t t'} h s hs hs' =>
        h ((((mem_sides X t).2 s).1 hs).symm.trans (((mem_sides X t').2 s).1 hs'))
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun s hs s' hs' h => ?_
      have h1 := (hss s).1 hs
      have h2 := (hss s').1 hs'
      have h3 := mt (sideSign_partner X hX s).1 (not_not.2 h1)
      have h4 := mt (sideSign_partner X hX s').1 (not_not.2 h2)
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h'
      exacts [h h', h4 (h' ▸ h1), h3 (h' ▸ h2), h (X.partner_involutive.injective h')]
    · exact List.mem_flatMap.2 ⟨s.1, by simp [ts], ((mem_sides X s.1).2 s).2 rfl⟩
    · by_cases h : X.sideSign s = 1
      · exact List.mem_flatMap.2 ⟨s, (hss s).2 h, by simp⟩
      · exact List.mem_flatMap.2 ⟨X.partner s, (hss _).2 ((sideSign_partner X hX s).2 h), by
          simp [X.partner_involutive s]⟩
  obtain ⟨w, hw⟩ := exists_bundleStep (sideEnds X e) hperm (tetrahedraWord (K := K) X e ts)
  have h1 := isPath_of_bundleStep (bot := bot) (top := top) hw (isPath_tetrahedraWord X e ts)
  have h2 := isPath_facesWord (bot := bot) (top := top) X e d hX ss fun s h => (hss s).1 h
  have h3 := isPath_append h1 (by simpa [List.flatMap_assoc] using h2)
  exact ⟨⟨_, h3⟩, ts, ss, w, Finset.nodup_toList _, by simp [ts], Finset.nodup_toList _, hss, hw,
    rfl⟩

/-- Every face has a circle of its colour. -/
theorem exists_cup_mem_facesWord {s : X.Tet × Fin 4} {ss : List (X.Tet × Fin 4)} (hs : s ∈ ss) :
    ∃ p q, (p, Piece.cup (d (X.face s.1 s.2), true), q) ∈ (facesWord X e d ss :
      List (SimpleTangle I K)) := by
  induction ss with
  | nil => simp at hs
  | cons s' ss ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, _, List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _
        (List.mem_map_of_mem List.mem_cons_self)))⟩
    · obtain ⟨p, q, h⟩ := ih hs
      exact ⟨p, q, List.mem_append_right _ h⟩

/-! ### Every chain mail -/

/-- The crossing of two bundles consists of crossings. -/
theorem exists_cross_of_mem_crossingWord {over : Bool} {s t : List (TangleEnd I)}
    {l : SimpleTangle I K} (hl : l ∈ crossingWord over s t) : ∃ a b, l.2.1 = .cross a b over := by
  have hpass (a : TangleEnd I) (p t : List (TangleEnd I)) {l : SimpleTangle I K}
      (hl : l ∈ Layer.pass a over p t) : ∃ a b, l.2.1 = .cross a b over := by
    induction t generalizing p with
    | nil => exact absurd hl List.not_mem_nil
    | cons b t ih =>
      rcases List.mem_cons.1 hl with rfl | hl
      exacts [⟨a, b, rfl⟩, ih _ hl]
  induction s generalizing l with
  | nil => exact absurd hl List.not_mem_nil
  | cons a s ih =>
    rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exacts [ih (l := l') hl', hpass a [] t (l := l') hl']

/-- Two bundles cross in as many points as there are pairs of their strands. -/
theorem length_crossingWord (over : Bool) (s t : List (TangleEnd I)) :
    (crossingWord over s t : List (SimpleTangle I K)).length = s.length * t.length := by
  have hpass (a : TangleEnd I) (p t : List (TangleEnd I)) :
      (Layer.pass a over p t : List (SimpleTangle I K)).length = t.length := by
    induction t generalizing p with
    | nil => rfl
    | cons b t ih => exact congrArg (· + 1) (ih _)
  induction s with
  | nil => exact (Nat.zero_mul _).symm
  | cons a s ih =>
    rw [crossingWord, List.length_append, List.length_map, List.length_map, ih, hpass,
      List.length_cons, Nat.succ_mul]

/-- The number of minima in a word of simple tangles. -/
def minima (w : List (SimpleTangle I K)) : ℕ :=
  w.countP fun l => l.2.1 matches .inr (.inr (.inl _))

/-- The number of crossings in a word of simple tangles. -/
def crossings (w : List (SimpleTangle I K)) : ℕ :=
  w.countP fun l => l.2.1 matches .inr (.inr (.inr _))

theorem minima_append (w w' : List (SimpleTangle I K)) :
    minima (w ++ w') = minima w + minima w' := List.countP_append

theorem crossings_append (w w' : List (SimpleTangle I K)) :
    crossings (w ++ w') = crossings w + crossings w' := List.countP_append

theorem minima_map_whisker (p q : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    minima (w.map (Layer.whisker p q)) = minima w := List.countP_map

theorem crossings_map_whisker (p q : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    crossings (w.map (Layer.whisker p q)) = crossings w := List.countP_map

theorem minima_crossingWord (over : Bool) (s t : List (TangleEnd I)) :
    minima (crossingWord over s t : List (SimpleTangle I K)) = 0 :=
  List.countP_eq_zero.2 fun l hl => by
    obtain ⟨a, b, h⟩ := exists_cross_of_mem_crossingWord hl
    simp [h, Piece.cross]

theorem crossings_crossingWord (over : Bool) (s t : List (TangleEnd I)) :
    crossings (crossingWord over s t : List (SimpleTangle I K)) = s.length * t.length :=
  (List.countP_eq_length.2 fun l hl => by
    obtain ⟨a, b, h⟩ := exists_cross_of_mem_crossingWord hl
    simp [h, Piece.cross]).trans (length_crossingWord over s t)

theorem length_sideEnds (s : X.Tet × Fin 4) : (sideEnds X e s).length = 3 := by
  rw [sideEnds]
  split_ifs <;> simp [dualEnds]

theorem minima_tetrahedraWord (ts : List X.Tet) :
    minima (tetrahedraWord X e ts : List (SimpleTangle I K)) = 6 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h (p q r s t u : TangleEnd I) :
        minima (tetrahedralWord p q r s t u : List (SimpleTangle I K)) = 6 := by
      rw [tetrahedralWord, minima_append, minima_map_whisker, minima_crossingWord]
      rfl
    rw [tetrahedraWord, minima_append, minima_map_whisker, ih, tetrahedronWord, List.length_cons]
    split_ifs <;> rw [h] <;> ring

theorem crossings_tetrahedraWord (ts : List X.Tet) :
    crossings (tetrahedraWord X e ts : List (SimpleTangle I K)) = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h (p q r s t u : TangleEnd I) :
        crossings (tetrahedralWord p q r s t u : List (SimpleTangle I K)) = 3 := by
      rw [tetrahedralWord, crossings_append, crossings_map_whisker, crossings_crossingWord]
      rfl
    rw [tetrahedraWord, crossings_append, crossings_map_whisker, ih, tetrahedronWord,
      List.length_cons]
    split_ifs <;> rw [h] <;> ring

theorem minima_facesWord (ss : List (X.Tet × Fin 4)) :
    minima (facesWord X e d ss : List (SimpleTangle I K)) = ss.length := by
  have hcaps (s : List (TangleEnd I)) : minima (capsWord s : List (SimpleTangle I K)) = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [facesWord, minima_append, minima_map_whisker, ih, faceWord, minima_append,
      minima_map_whisker, hcaps, encirclingWord, ← List.singleton_append, minima_append,
      minima_append, minima_map_whisker, minima_append, minima_crossingWord, minima_crossingWord,
      List.length_cons]
    exact add_comm _ _

theorem crossings_facesWord (ss : List (X.Tet × Fin 4)) :
    crossings (facesWord X e d ss : List (SimpleTangle I K)) = 6 * ss.length := by
  have hcaps (s : List (TangleEnd I)) : crossings (capsWord s : List (SimpleTangle I K)) = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [facesWord, crossings_append, crossings_map_whisker, ih, faceWord, crossings_append,
      crossings_map_whisker, hcaps, encirclingWord, ← List.singleton_append, crossings_append,
      crossings_append, crossings_map_whisker, crossings_append, crossings_crossingWord,
      crossings_crossingWord, length_sideEnds, List.length_cons]
    change 0 + (3 * 1 + 1 * 3 + 0) + 0 + 6 * ss.length = 6 * (ss.length + 1)
    ring

/-- On the way the minima do not change, and every step gives nine crossings. -/
theorem exists_of_bundleStep {P Q : List (X.Tet × Fin 4) × List (SimpleTangle I K)}
    (h : Relation.ReflTransGen (BundleStep (sideEnds X e)) P Q) :
    minima Q.2 = minima P.2 ∧ ∃ k, crossings Q.2 = crossings P.2 + 9 * k := by
  induction h with
  | refl => exact ⟨rfl, 0, rfl⟩
  | tail _ h ih =>
    obtain ⟨h1, k, h2⟩ := ih
    obtain ⟨L, R, x, y, over, -, rfl⟩ := h
    constructor
    · rw [minima_append, minima_map_whisker, minima_crossingWord, h1]
      rfl
    · refine ⟨k + 1, ?_⟩
      rw [crossings_append, crossings_map_whisker, crossings_crossingWord, length_sideEnds,
        length_sideEnds, h2]
      ring

/-- Every tetrahedron has two positive sides. -/
theorem length_positiveSides {ss : List (X.Tet × Fin 4)} (h : ss.Nodup)
    (hss : ∀ s, s ∈ ss ↔ X.sideSign s = 1) : ss.length = 2 * Fintype.card X.Tet := by
  classical
  have h1 : ss.toFinset = Finset.univ.filter fun s => X.sideSign s = 1 := by
    ext s
    simp [hss]
  rw [← List.toFinset_card_of_nodup h, h1, Finset.card_filter, Fintype.sum_prod_type]
  have h2 (t : X.Tet) : ∑ i : Fin 4, (if X.sideSign (t, i) = 1 then 1 else 0) = 2 := by
    have hs (i : Fin 4) : X.sideSign (t, i) = (-1) ^ (i : ℕ) * X.sign t := rfl
    simp only [hs]
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> rw [h] <;> rfl
  rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- A list of all tetrahedra. -/
theorem length_tetrahedra {ts : List X.Tet} (h : ts.Nodup) (hts : ∀ t, t ∈ ts) :
    ts.length = Fintype.card X.Tet := by
  classical
  rw [← List.toFinset_card_of_nodup h,
    Finset.eq_univ_of_forall fun t => List.mem_toFinset.2 (hts t)]
  rfl

/-- Every chain mail has eight minima for each tetrahedron: six belong to the tetrahedron, and one
to each of the faces, which are twice as many as the tetrahedra. -/
theorem minima_of_isChainMail {D : SlicedTangle bot top [] []} (h : IsChainMail X e d D) :
    minima D.1 = 8 * Fintype.card X.Tet := by
  obtain ⟨ts, ss, w, hts, hts', hss, hss', hw, hD⟩ := h
  rw [hD, minima_append, minima_facesWord, (exists_of_bundleStep X e hw).1, minima_tetrahedraWord,
    length_positiveSides X hss hss', length_tetrahedra X hts hts']
  ring

/-- Every chain mail has three crossings for each tetrahedron and six for each face, and two sides
that are carried past each other give nine crossings. -/
theorem crossings_of_isChainMail {D : SlicedTangle bot top [] []} (h : IsChainMail X e d D) :
    ∃ k, crossings D.1 = 15 * Fintype.card X.Tet + 9 * k := by
  obtain ⟨ts, ss, w, hts, hts', hss, hss', hw, hD⟩ := h
  obtain ⟨-, k, hk⟩ := exists_of_bundleStep X e hw
  refine ⟨k, ?_⟩
  rw [hD, crossings_append, crossings_facesWord, hk, crossings_tetrahedraWord,
    length_positiveSides X hss hss', length_tetrahedra X hts hts']
  ring

/-- The empty diagram is no chain mail of a triangulation with a tetrahedron. -/
theorem not_isChainMail_id [Nonempty X.Tet] :
    ¬ IsChainMail X e d (SlicedTangle.id [] : SlicedTangle bot top [] []) := fun h => by
  have h1 : 0 = 8 * Fintype.card X.Tet := minima_of_isChainMail X e d h
  have h2 := Fintype.card_pos (α := X.Tet)
  omega

variable {X e d} [DecidableEq I] {D : SlicedTangle bot top [] []}

/-- The circles of the faces have framing zero, and no two of them are linked. -/
theorem linkingMatrix_face_face (h : IsChainMail X e d D) (hX : X.IsClosed)
    (hd : Function.Injective d) (hde : ∀ x y, e x ≠ d y) (f g : X.Face) :
    D.linkingMatrix (d f) (d g) = 0 :=
  h.linkingMatrix_face_face hX hd hde f g

/-- The circle of a face is linked with the circle of an edge once for every side of the triangle
that is this edge: positively for the sides `01` and `12`, negatively for the side `02`. -/
theorem linkingMatrix_face_edge [DecidableEq X.Edge] (h : IsChainMail X e d D) (hX : X.IsClosed)
    (he : Function.Injective e) (hd : Function.Injective d) (hde : ∀ x y, e x ≠ d y)
    {s : X.Tet × Fin 4} (hs : X.sideSign s = 1) (a : X.Edge) :
    let side (j k : Fin 3) (hjk : j ≠ k) : X.Edge := X.edge s.1 ⟨{s.2.succAbove j, s.2.succAbove k},
      Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩
    D.linkingMatrix (d (X.face s.1 s.2)) (e a) =
      (if side 0 1 (by decide) = a then 1 else 0) + (if side 1 2 (by decide) = a then 1 else 0) -
        if side 0 2 (by decide) = a then 1 else 0 :=
  h.linkingMatrix_face_edge hX he hd hde hs a

end Published3.ChainMailSanity
