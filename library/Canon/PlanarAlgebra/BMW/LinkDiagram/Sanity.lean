/-
Tests for the link diagrams of closed networks labelled by `R` and `Q`.
-/
import Canon.PlanarAlgebra.BMW.LinkDiagram
import Canon.Diagram.Code
import Canon.Diagram.Reidemeister
import Canon.Diagram.Sliced
import Canon.Lemmas.BMWPlanar.ClosedRelations
import Canon.Lemmas.BMWPlanar.CodeMoves
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.StateSumBridge
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the link diagrams of closed networks

The codes read off small networks are compared with the codes written by hand, through the list
of numbers `Diagram.PD.codeList`: the number of crossings, the partner of every dart, the over
bits and one zero for every closed string without crossings.  They are also compared with the
codes that `Diagram.Sliced.toPD` reads off the same pictures, written as sliced link diagrams
with `R` as the positive crossing: the two differ by a relabelling.

The second half follows the reading of a list of slices that fit one below the other: every
slice finds its ends on the line, every string without end points on boxes has both its ends on
the line, and every end point of a box read so far is on the line or in exactly one pair
(`pairCorners_foldl_readSlice`).  The code of a closed network has one crossing for every box
(`numCrossings_diagramOfWord`), and its arcs are the pairs of the reading (`edge_diagramOfWord`).

The last sections read off the crossing of every box of a network with one label
(`linkDiagrams_one_label`) and evaluate the Kauffman bracket of the diagram of the closure of a
box (`kauffmanBracket_of_mem_linkDiagrams_closure`).
-/

namespace PlanarAlgebraB

namespace BMW

open Diagram

/-- A closed string. -/
def loopWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cup 0]

/-- The closure of a box on two strings: both its strings are closed around the right. -/
def closureWord (l : Label 2) : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.box 0 l, Slice.cup 1, Slice.cup 0]

/-- The closure of two boxes, one above the other, on two strings. -/
def closureWord₂ (l l' : Label 2) : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.box 0 l, Slice.box 0 l', Slice.cup 1, Slice.cup 0]

/-- The closure of three boxes labelled `R` on two strings. -/
def trefoilWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.box 0 Label.R, Slice.box 0 Label.R, Slice.box 0 Label.R,
    Slice.cup 1, Slice.cup 0]

/-- A closed string has the code without crossings and with one component, and two closed
strings, nested or side by side, the code with two. -/
theorem diagramOfWord_loops :
    (diagramOfWord loopWord).codeList = [0, 0] ∧
      (diagramOfWord [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0]).codeList = [0, 0, 0] ∧
        (diagramOfWord (loopWord ++ loopWord)).codeList = [0, 0, 0] := by
  decide

/-- The closure of `R`: one crossing, the arcs join the darts 0, 1 and the darts 2, 3, and the
strand through the darts 1 and 3 is over; for `Q` the other strand is over. -/
theorem diagramOfWord_closure :
    (diagramOfWord (closureWord Label.R)).codeList = [1, 1, 0, 3, 2, 1] ∧
      (diagramOfWord (closureWord Label.Q)).codeList = [1, 1, 0, 3, 2, 0] := by
  decide

/-- The link diagram of the closure of a box: the code read off its five slices is one of the
codes of the network, a crossing with a curl on either side, and the label tells which strand
is over. -/
theorem linkDiagrams_closure :
    (∀ (l : Label 2) (h : Valid false 0 (closureWord l) 0),
        diagramOfWord (closureWord l) ∈ linkDiagrams (TangleB.ofWord (closureWord l) h)) ∧
      (diagramOfWord (closureWord Label.R)).codeList = [1, 1, 0, 3, 2, 1] ∧
      (diagramOfWord (closureWord Label.Q)).codeList = [1, 1, 0, 3, 2, 0] :=
  ⟨fun l h => ⟨closureWord l, h, rfl, rfl⟩, by decide, by decide⟩

/-- A box with its upper end points joined and its lower end points joined. -/
theorem diagramOfWord_cap_box_cup :
    (diagramOfWord [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 0]).codeList =
      [1, 3, 2, 1, 0, 1] := by
  decide

/-- The closure of two boxes is a diagram of the Hopf link when the labels are equal. -/
theorem diagramOfWord_hopf :
    (diagramOfWord (closureWord₂ Label.R Label.R)).codeList = [2, 5, 4, 7, 6, 1, 0, 3, 2, 1, 1] ∧
      (diagramOfWord (closureWord₂ Label.R Label.Q)).codeList =
        [2, 5, 4, 7, 6, 1, 0, 3, 2, 1, 0] := by
  decide

/-- The closure of three boxes labelled `R` is a diagram of a trefoil. -/
theorem diagramOfWord_trefoil :
    (diagramOfWord trefoilWord).codeList = [3, 9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6, 1, 1, 1] := by
  decide

/-- A network with a box whose upper end points are joined by a cap, a closed string inside a
zigzag and a closed string around everything: one crossing and two components without
crossings. -/
theorem diagramOfWord_mixed :
    (diagramOfWord [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 4, Slice.box 2 Label.R,
      Slice.cup 1, Slice.cup 2, Slice.cup 1, Slice.cup 0]).codeList = [1, 3, 2, 1, 0, 1, 0, 0] := by
  decide

/-- A network whose outer region is shaded: a box inside a closed string. -/
theorem diagramOfWord_shaded :
    (diagramOfWord [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.box 1 Label.Q, Slice.cup 2,
      Slice.cup 1, Slice.cup 0]).codeList = [1, 1, 0, 3, 2, 0, 0] := by
  decide

/-- Lists of slices that are not closed networks give the code without components. -/
theorem diagramOfWord_not_closed :
    (diagramOfWord [Slice.cap 0]).codeList = [0] ∧
      (diagramOfWord [Slice.box 0 Label.R]).codeList = [0] ∧
        (diagramOfWord [Slice.cap 0, Slice.cup 1]).codeList = [0] ∧
          (diagramOfWord [Slice.cap 0, Slice.box 0 Label.R]).codeList = [0] := by
  decide

/-- The numbers of components: the closure of one box is a knot, of two equal boxes a link of
two components, of three a knot again. -/
theorem diagramOfWord_numComponents :
    (diagramOfWord (closureWord Label.R)).numComponentsB = 1 ∧
      (diagramOfWord (closureWord₂ Label.R Label.R)).numComponentsB = 2 ∧
        (diagramOfWord trefoilWord).numComponentsB = 1 := by
  decide

/-- The codes read off these networks are planar. -/
theorem diagramOfWord_isPlanar :
    (diagramOfWord (closureWord Label.R)).IsPlanar ∧
      (diagramOfWord (closureWord₂ Label.R Label.Q)).IsPlanar ∧
        (diagramOfWord trefoilWord).IsPlanar := by
  decide

/-- Joining the two right end points of `R` makes a positive curl: the closure of `R` is a
circle with a curl of writhe `+1` added. -/
theorem closure_R_addsCurl :
    PD.AddsCurl true (circles 1) (diagramOfWord (closureWord Label.R)) := by
  refine ⟨(⟨0, by decide⟩, 2), by decide, by decide, fun c => c.elim0, fun c => c.elim0, ?_⟩
  refine ⟨by decide, fun c => c.elim0, ?_, fun c => c.elim0, fun c => c.elim0⟩
  decide

/-- Joining the two right end points of `Q` makes a negative curl. -/
theorem closure_Q_addsCurl :
    PD.AddsCurl false (circles 1) (diagramOfWord (closureWord Label.Q)) := by
  refine ⟨(⟨0, by decide⟩, 2), by decide, by decide, fun c => c.elim0, fun c => c.elim0, ?_⟩
  refine ⟨by decide, fun c => c.elim0, ?_, fun c => c.elim0, fun c => c.elim0⟩
  decide

/-- Exchanging `R` and `Q` in a network changes every crossing of its diagram. -/
theorem diagramOfWord_mirror :
    (diagramOfWord (closureWord₂ Label.Q Label.Q)).codeList =
      (diagramOfWord (closureWord₂ Label.R Label.R)).mirror.codeList := by
  decide

/-- The code read off a list of slices is a code of the network that the list represents. -/
theorem diagramOfWord_mem_linkDiagrams {s : Bool} (w : List (Slice Label)) (h : Valid s 0 w 0) :
    diagramOfWord w ∈ linkDiagrams (TangleB.ofWord w h) :=
  ⟨w, h, rfl, rfl⟩

/-- The empty network has the code without crossings and without components among its
codes. -/
theorem diagramOfWord_nil :
    diagramOfWord [] ∈ linkDiagrams (1 : TangleB Label false 0 0) ∧
      (diagramOfWord []).codeList = [0] :=
  ⟨⟨[], rfl, rfl, rfl⟩, by decide⟩

/-- The number of boxes of a list of slices. -/
def boxCount (w : List (Slice Label)) : ℕ :=
  w.countP fun g => g.2.isRight

theorem boxCount_append (u v : List (Slice Label)) :
    boxCount (u ++ v) = boxCount u + boxCount v :=
  List.countP_append

theorem boxCount_cons (g : Slice Label) (w : List (Slice Label)) :
    boxCount (g :: w) = boxCount [g] + boxCount w :=
  boxCount_append [g] w

theorem boxCount_caps (f : ℕ → ℕ) (l : List ℕ) :
    boxCount (l.map fun t => Slice.cap (f t)) = 0 := by
  simp [boxCount, List.countP_eq_zero, Slice.cap]

theorem boxCount_cups (f : ℕ → ℕ) (l : List ℕ) :
    boxCount (l.map fun t => Slice.cup (f t)) = 0 := by
  simp [boxCount, List.countP_eq_zero, Slice.cup]

theorem boxCount_step {w w' : List (Slice Label)} (h : Step (fun _ => True) w w') :
    boxCount w = boxCount w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [boxCount_append]
  congr 2
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · rfl
  · rfl
  · rcases g with ⟨j, (_ | _) | y⟩ <;> rcases t with (_ | _) | z <;>
      simp [boxCount, List.countP_cons, Slice.pos, Slice.top, Slice.bot, add_comm]
  · rw [boxCount_append, boxCount_caps, boxCount_cons (Slice.box (i + (k + k)) x), boxCount_cups]
    rfl
  · rw [boxCount_append, boxCount_caps, boxCount_cons (Slice.box (i + (k + k)) x), boxCount_cups]
    rfl

theorem joinEnds_flags (t t' : StringEnd) (rd : Reading) :
    (joinEnds t t' rd).2.2.2.1 = rd.2.2.2.1 := by
  rcases t with d | m <;> rcases t' with d' | m' <;> simp only [joinEnds]
  split_ifs <;> rfl

theorem attach_flags (t : StringEnd) (i : ℕ) (rd : Reading) :
    (attach t i rd).2.2.2.1 = rd.2.2.2.1 := by
  unfold attach
  split
  · rfl
  · rw [joinEnds_flags]

theorem readSlice_flags (rd : Reading) (g : Slice Label) :
    (readSlice rd g).2.2.2.1.length = rd.2.2.2.1.length + boxCount [g] := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · simp only [readSlice]
    split
    · rw [joinEnds_flags]; rfl
    · rfl
  · rfl
  · cases x <;> simp [readSlice, readBox, attach_flags, boxCount]

theorem foldl_readSlice_flags (w : List (Slice Label)) (rd : Reading) :
    (w.foldl readSlice rd).2.2.2.1.length = rd.2.2.2.1.length + boxCount w := by
  induction w generalizing rd with
  | nil => rfl
  | cons g w ih =>
    rw [List.foldl_cons, ih, readSlice_flags, boxCount_cons g w, add_assoc]

/-- The code read off a list of slices has at most as many crossings as the list has boxes. -/
theorem numCrossings_diagramOfWord_le (w : List (Slice Label)) :
    (diagramOfWord w).numCrossings ≤ boxCount w := by
  unfold diagramOfWord
  split_ifs
  · show (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length ≤ boxCount w
    rw [foldl_readSlice_flags]
    simp
  · exact Nat.zero_le _

/-- The end points of boxes that occur in a list of pairs. -/
def pairCorners (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℕ) :=
  pairs.flatMap fun p => [p.1, p.2]

/-- The end points of `n` boxes. -/
def allCorners (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun c => [(c, 0), (c, 1), (c, 2), (c, 3)]

/-- The end points of `n` boxes are the pairs of a box below `n` and a number below 4. -/
theorem mem_allCorners {n : ℕ} {x : ℕ × ℕ} : x ∈ allCorners n ↔ x.1 < n ∧ x.2 < 4 := by
  rcases x with ⟨c, j⟩
  simp only [allCorners, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨c', hc', h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hc', by norm_num⟩
  · rintro ⟨hc, hj⟩
    refine ⟨c, hc, ?_⟩
    omega

/-- The list of the end points of `n` boxes has no repetition. -/
theorem nodup_allCorners (n : ℕ) : (allCorners n).Nodup := by
  unfold allCorners
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => by simp, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := n))
  intro a b _ _ hab
  simp only [Function.onFun, List.disjoint_left]
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  apply hab
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with h | h | h | h <;>
    simpa using congrArg Prod.fst h

/-- The partner of an end point of a box, when the first pair that contains it is known. -/
theorem partner_of_find {n : ℕ} {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))} {d : Fin n × ZMod 4}
    {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) = some p) :
    partner n pairs d =
      if p.1 = (d.1.1, d.2.val) then
        if h : p.2.1 < n then (⟨p.2.1, h⟩, (p.2.2 : ZMod 4)) else d
      else
        if h : p.1.1 < n then (⟨p.1.1, h⟩, (p.1.2 : ZMod 4)) else d := by
  show (match pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) with
    | none => d
    | some p =>
      if p.1 = (d.1.1, d.2.val) then
        if h : p.2.1 < n then (⟨p.2.1, h⟩, (p.2.2 : ZMod 4)) else d
      else
        if h : p.1.1 < n then (⟨p.1.1, h⟩, (p.1.2 : ZMod 4)) else d) = _
  rw [h]

/-- When the pairs contain every end point of the `n` boxes exactly once, the partner of an end
point is the other end point of its pair: the partner map is an involution without fixed
points. -/
theorem partner_spec {n : ℕ} {pairs : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : (pairCorners pairs).Perm (allCorners n)) :
    (∀ d, partner n pairs (partner n pairs d) = d) ∧ ∀ d, partner n pairs d ≠ d := by
  have hnd : (pairCorners pairs).Nodup := h.nodup_iff.2 (nodup_allCorners n)
  unfold pairCorners at hnd
  rw [List.nodup_flatMap] at hnd
  obtain ⟨hnd1, hnd2⟩ := hnd
  have hne : ∀ p ∈ pairs, p.1 ≠ p.2 := fun p hp => by
    have := hnd1 p hp
    simpa using this
  have huniq : ∀ p ∈ pairs, ∀ q ∈ pairs, ∀ x, (p.1 = x ∨ p.2 = x) → (q.1 = x ∨ q.2 = x) →
      q = p := by
    intro p hp q hq x hx hx'
    by_contra hpq
    have hd := @List.Pairwise.forall _ _ _ ⟨fun a b hab => List.Disjoint.symm hab⟩ hnd2 _ hq _ hp
      hpq
    simp only [List.disjoint_left] at hd
    refine hd (a := x) ?_ ?_
    · rcases hx' with rfl | rfl <;> simp
    · rcases hx with rfl | rfl <;> simp
  have hmem : ∀ p ∈ pairs, (p.1.1 < n ∧ p.1.2 < 4) ∧ p.2.1 < n ∧ p.2.2 < 4 := fun p hp =>
    ⟨mem_allCorners.1 (h.mem_iff.1 (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
      mem_allCorners.1 (h.mem_iff.1 (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩
  have hex : ∀ d : Fin n × ZMod 4, ∃ p ∈ pairs,
      p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val) := by
    intro d
    have hd : (d.1.1, d.2.val) ∈ pairCorners pairs :=
      h.mem_iff.2 (mem_allCorners.2 ⟨d.1.2, ZMod.val_lt d.2⟩)
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hd
    refine ⟨p, hp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact Or.inl hx.symm
    · exact Or.inr hx.symm
  have hfind : ∀ (d : Fin n × ZMod 4) (p : (ℕ × ℕ) × (ℕ × ℕ)), p ∈ pairs →
      (p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) →
      pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) = some p := by
    intro d p hp hx
    cases hf : pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) with
    | none =>
      have := List.find?_eq_none.1 hf p hp
      simp at this
      exact absurd hx (by tauto)
    | some q =>
      have hq := List.mem_of_find?_eq_some hf
      have hq' := List.find?_some hf
      simp only [decide_eq_true_eq] at hq'
      rw [huniq p hp q hq _ hx hq']
  have h1 : ∀ (d : Fin n × ZMod 4) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ pairs),
      p.1 = (d.1.1, d.2.val) →
      partner n pairs d = (⟨p.2.1, (hmem p hp).2.1⟩, (p.2.2 : ZMod 4)) := by
    intro d p hp hx
    rw [partner_of_find (hfind d p hp (Or.inl hx)), if_pos hx, dif_pos (hmem p hp).2.1]
  have h2 : ∀ (d : Fin n × ZMod 4) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ pairs),
      p.2 = (d.1.1, d.2.val) →
      partner n pairs d = (⟨p.1.1, (hmem p hp).1.1⟩, (p.1.2 : ZMod 4)) := by
    intro d p hp hx
    have hne' : ¬ p.1 = (d.1.1, d.2.val) := fun e => hne p hp (e.trans hx.symm)
    rw [partner_of_find (hfind d p hp (Or.inr hx)), if_neg hne', dif_pos (hmem p hp).1.1]
  have hval : ∀ j : ℕ, j < 4 → ((j : ZMod 4)).val = j := fun j hj => ZMod.val_natCast_of_lt hj
  have hback : ∀ (d : Fin n × ZMod 4) (c : ℕ) (j : ℕ) (hc : c < n), (c, j) = (d.1.1, d.2.val) →
      ((⟨c, hc⟩ : Fin n), (j : ZMod 4)) = d := by
    rintro ⟨⟨c', hc'⟩, z⟩ c j hc hcj
    simp only [Prod.mk.injEq] at hcj
    obtain ⟨rfl, rfl⟩ := hcj
    simp
  refine ⟨fun d => ?_, fun d => ?_⟩
  · obtain ⟨p, hp, hx | hx⟩ := hex d
    · rw [h1 d p hp hx]
      rw [h2 _ p hp (by simp [hval _ (hmem p hp).2.2])]
      exact hback d _ _ _ hx
    · rw [h2 d p hp hx]
      rw [h1 _ p hp (by simp [hval _ (hmem p hp).1.2])]
      exact hback d _ _ _ hx
  · obtain ⟨p, hp, hx | hx⟩ := hex d
    · rw [h1 d p hp hx]
      intro e
      apply hne p hp
      rw [hx, ← e]
      simp [hval _ (hmem p hp).2.2]
    · rw [h2 d p hp hx]
      intro e
      apply hne p hp
      rw [hx, ← e]
      simp [hval _ (hmem p hp).1.2]

/-- The end points of boxes among the ends on a line. -/
def rowCorners (row : List StringEnd) : List (ℕ × ℕ) :=
  row.filterMap Sum.getLeft?

/-- The end points of boxes that occur in a reading, on the line or in a pair. -/
def heldCorners (rd : Reading) : List (ℕ × ℕ) :=
  rowCorners rd.1 ++ pairCorners rd.2.1

/-- The number of times an end occurs on a line. -/
def occurrences (x : StringEnd) (row : List StringEnd) : ℕ :=
  row.countP fun t => t = x

/-- An end occurs once more on a line to which it is added. -/
theorem occurrences_cons_self (x : StringEnd) (row : List StringEnd) :
    occurrences x (x :: row) = occurrences x row + 1 := by
  simp [occurrences]

/-- Adding another end to a line does not change how often an end occurs. -/
theorem occurrences_cons_of_ne {x t : StringEnd} (h : t ≠ x) (row : List StringEnd) :
    occurrences x (t :: row) = occurrences x row := by
  simp [occurrences, h]

/-- The order of the ends on a line does not change how often an end occurs. -/
theorem occurrences_perm {row row' : List StringEnd} (h : row.Perm row') (x : StringEnd) :
    occurrences x row = occurrences x row' :=
  h.countP_eq _

/-- An end occurs zero times on a line exactly when it is not on the line. -/
theorem occurrences_eq_zero {x : StringEnd} {row : List StringEnd} :
    occurrences x row = 0 ↔ x ∉ row := by
  simp only [occurrences, List.countP_eq_zero, decide_eq_true_eq]
  exact ⟨fun h hx => h x hx rfl, fun h a ha e => h (e ▸ ha)⟩

/-- Every string without end points on boxes that has an end on the line has both ends on it. -/
def PairedStrings (row : List StringEnd) : Prop :=
  ∀ m, occurrences (Sum.inr m) row = 0 ∨ occurrences (Sum.inr m) row = 2

/-- Whether the strings of a line have both ends on it does not depend on the order of the
ends. -/
theorem PairedStrings.perm {row row' : List StringEnd} (h : PairedStrings row)
    (hp : row.Perm row') :
    PairedStrings row' := fun m => by
  rw [← occurrences_perm hp]
  exact h m

/-- Replacing an end keeps the number of ends on the line. -/
theorem length_replaceEnd (old new : StringEnd) (row : List StringEnd) :
    (replaceEnd old new row).length = row.length := by
  simp [replaceEnd]

/-- After an end is replaced, every end on the line is the new end or was on the line. -/
theorem mem_replaceEnd {old new x : StringEnd} {row : List StringEnd}
    (h : x ∈ replaceEnd old new row) : x = new ∨ x ∈ row := by
  simp only [replaceEnd, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ht

/-- Replacing an end on a line, one end at a time. -/
theorem replaceEnd_cons (old new t : StringEnd) (r : List StringEnd) :
    replaceEnd old new (t :: r) = (if t = old then new else t) :: replaceEnd old new r :=
  rfl

/-- Replacing an end does not change how often a third end occurs. -/
theorem occurrences_replaceEnd_of_ne {old new x : StringEnd} (h1 : x ≠ old) (h2 : x ≠ new)
    (row : List StringEnd) : occurrences x (replaceEnd old new row) = occurrences x row := by
  induction row with
  | nil => rfl
  | cons t r ih =>
    rw [replaceEnd_cons]
    by_cases ht : t = old
    · subst ht
      rw [if_pos rfl, occurrences_cons_of_ne (Ne.symm h2), occurrences_cons_of_ne (Ne.symm h1), ih]
    · rw [if_neg ht]
      by_cases htx : t = x
      · subst htx
        rw [occurrences_cons_self, occurrences_cons_self, ih]
      · rw [occurrences_cons_of_ne htx, occurrences_cons_of_ne htx, ih]

/-- After an end is replaced by another, it no longer occurs. -/
theorem occurrences_replaceEnd_old {old new : StringEnd} (hne : old ≠ new) (row : List StringEnd) :
    occurrences old (replaceEnd old new row) = 0 := by
  induction row with
  | nil => rfl
  | cons t r ih =>
    rw [replaceEnd_cons]
    by_cases ht : t = old
    · rw [if_pos ht, occurrences_cons_of_ne (Ne.symm hne), ih]
    · rw [if_neg ht, occurrences_cons_of_ne ht, ih]

/-- After an end is replaced by another, the other occurs as often as both did. -/
theorem occurrences_replaceEnd_new {old new : StringEnd} (hne : old ≠ new) (row : List StringEnd) :
    occurrences new (replaceEnd old new row) = occurrences new row + occurrences old row := by
  induction row with
  | nil => rfl
  | cons t r ih =>
    rw [replaceEnd_cons]
    by_cases ht : t = old
    · subst ht
      rw [if_pos rfl, occurrences_cons_self, occurrences_cons_self, occurrences_cons_of_ne hne, ih]
      omega
    · rw [if_neg ht, occurrences_cons_of_ne ht]
      by_cases ht' : t = new
      · subst ht'
        rw [occurrences_cons_self, occurrences_cons_self, ih]
        omega
      · rw [occurrences_cons_of_ne ht', occurrences_cons_of_ne ht', ih]

/-- Replacing an end that is not on the line changes nothing. -/
theorem replaceEnd_of_not_mem {old new : StringEnd} {row : List StringEnd} (h : old ∉ row) :
    replaceEnd old new row = row := by
  induction row with
  | nil => rfl
  | cons t r ih =>
    have ht : t ≠ old := fun e => h (e ▸ List.mem_cons_self)
    rw [replaceEnd_cons, ih (fun hm => h (List.mem_cons_of_mem _ hm)), if_neg ht]

/-- An end point of a box added to a line is added to the end points of boxes on it. -/
theorem rowCorners_cons_inl (d : ℕ × ℕ) (row : List StringEnd) :
    rowCorners (Sum.inl d :: row) = d :: rowCorners row := rfl

/-- The end of a string without end points on boxes adds no end point of a box to a line. -/
theorem rowCorners_cons_inr (m : ℕ) (row : List StringEnd) :
    rowCorners (Sum.inr m :: row) = rowCorners row := rfl

/-- The end points of boxes on two lines put side by side. -/
theorem rowCorners_append (row row' : List StringEnd) :
    rowCorners (row ++ row') = rowCorners row ++ rowCorners row' :=
  List.filterMap_append

/-- Reordering a line reorders the end points of boxes on it. -/
theorem rowCorners_perm {row row' : List StringEnd} (h : row.Perm row') :
    (rowCorners row).Perm (rowCorners row') :=
  h.filterMap _

/-- Handing an end point of a box to the other end of a string: the end point now hangs where
that end was. -/
theorem rowCorners_replaceEnd_inl {m : ℕ} {d : ℕ × ℕ} {row : List StringEnd}
    (h : occurrences (Sum.inr m) row = 1) :
    (rowCorners (replaceEnd (Sum.inr m) (Sum.inl d) row)).Perm (d :: rowCorners row) := by
  induction row with
  | nil => simp [occurrences] at h
  | cons t r ih =>
    rw [replaceEnd_cons]
    by_cases ht : t = Sum.inr m
    · subst ht
      rw [occurrences_cons_self] at h
      have h0 : Sum.inr m ∉ r := occurrences_eq_zero.1 (by omega)
      rw [if_pos rfl, replaceEnd_of_not_mem h0, rowCorners_cons_inl, rowCorners_cons_inr]
    · rw [if_neg ht]
      rw [occurrences_cons_of_ne ht] at h
      rcases t with e | m'
      · rw [rowCorners_cons_inl, rowCorners_cons_inl]
        exact ((ih h).cons e).trans (List.Perm.swap d e _)
      · rw [rowCorners_cons_inr, rowCorners_cons_inr]
        exact ih h

/-- Renaming a string without end points on boxes keeps the end points of boxes on the line. -/
theorem rowCorners_replaceEnd_inr (m m' : ℕ) (row : List StringEnd) :
    rowCorners (replaceEnd (Sum.inr m') (Sum.inr m) row) = rowCorners row := by
  induction row with
  | nil => rfl
  | cons t r ih =>
    rw [replaceEnd_cons]
    rcases t with e | m''
    · rw [if_neg (by simp), rowCorners_cons_inl, rowCorners_cons_inl, ih]
    · split_ifs
      · rw [rowCorners_cons_inr, rowCorners_cons_inr, ih]
      · rw [rowCorners_cons_inr, rowCorners_cons_inr, ih]

/-- Adding an end point of a box to a line does not change how often the end of a string
without end points on boxes occurs. -/
theorem occurrences_inr_cons_inl (m : ℕ) (d : ℕ × ℕ) (row : List StringEnd) :
    occurrences (Sum.inr m) (Sum.inl d :: row) = occurrences (Sum.inr m) row :=
  occurrences_cons_of_ne (by simp) row

/-- Joining two ends of a line on which every string without end points on boxes has both its
ends: this is again so on the remaining line, the end points of boxes of the two ends are kept,
on the line or in a pair, and no new string appears. -/
theorem joinEnds_spec (t t' : StringEnd) (row : List StringEnd)
    (rest : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × List Bool × ℕ) (h : PairedStrings (t :: t' :: row)) :
    PairedStrings (joinEnds t t' (row, rest)).1 ∧
      (heldCorners (joinEnds t t' (row, rest))).Perm
          (rowCorners [t, t'] ++ heldCorners (row, rest)) ∧
        (joinEnds t t' (row, rest)).1.length = row.length ∧
          (joinEnds t t' (row, rest)).2.2.2 = rest.2.2 ∧
            ∀ m, Sum.inr m ∈ (joinEnds t t' (row, rest)).1 → Sum.inr m ∈ t :: t' :: row := by
  rcases t with d | m <;> rcases t' with d' | m'
  · refine ⟨fun m => ?_, ?_, rfl, rfl, fun m hm => ?_⟩
    · have := h m
      rwa [occurrences_inr_cons_inl, occurrences_inr_cons_inl] at this
    · show (rowCorners row ++ (d :: d' :: pairCorners rest.1)).Perm
        (d :: d' :: (rowCorners row ++ pairCorners rest.1))
      exact (List.perm_middle.trans (List.perm_middle.cons d))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  · have h1 : occurrences (Sum.inr m') row = 1 := by
      have := h m'
      rw [occurrences_inr_cons_inl, occurrences_cons_self] at this
      omega
    have hne : (Sum.inr m' : StringEnd) ≠ Sum.inl d := by simp
    refine ⟨fun m => ?_, ?_, length_replaceEnd _ _ _, rfl, fun m hm => ?_⟩
    · by_cases hm : m = m'
      · subst hm
        exact Or.inl (occurrences_replaceEnd_old hne row)
      · have hne' : (Sum.inr m : StringEnd) ≠ Sum.inr m' := fun e => hm (Sum.inr.inj e)
        have := h m
        rw [occurrences_inr_cons_inl, occurrences_cons_of_ne (Ne.symm hne')] at this
        show occurrences (Sum.inr m) (replaceEnd (Sum.inr m') (Sum.inl d) row) = 0 ∨
          occurrences (Sum.inr m) (replaceEnd (Sum.inr m') (Sum.inl d) row) = 2
        rwa [occurrences_replaceEnd_of_ne hne' (by simp)]
    · show (rowCorners (replaceEnd (Sum.inr m') (Sum.inl d) row) ++ pairCorners rest.1).Perm
        (d :: (rowCorners row ++ pairCorners rest.1))
      exact (rowCorners_replaceEnd_inl h1).append_right _
    · rcases mem_replaceEnd hm with e | hm'
      · simp at e
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')
  · have h1 : occurrences (Sum.inr m) row = 1 := by
      have := h m
      rw [occurrences_cons_self, occurrences_inr_cons_inl] at this
      omega
    have hne : (Sum.inr m : StringEnd) ≠ Sum.inl d' := by simp
    refine ⟨fun k => ?_, ?_, length_replaceEnd _ _ _, rfl, fun k hk => ?_⟩
    · by_cases hk : k = m
      · subst hk
        exact Or.inl (occurrences_replaceEnd_old hne row)
      · have hne' : (Sum.inr k : StringEnd) ≠ Sum.inr m := fun e => hk (Sum.inr.inj e)
        have := h k
        rw [occurrences_cons_of_ne (Ne.symm hne'), occurrences_inr_cons_inl] at this
        show occurrences (Sum.inr k) (replaceEnd (Sum.inr m) (Sum.inl d') row) = 0 ∨
          occurrences (Sum.inr k) (replaceEnd (Sum.inr m) (Sum.inl d') row) = 2
        rwa [occurrences_replaceEnd_of_ne hne' (by simp)]
    · show (rowCorners (replaceEnd (Sum.inr m) (Sum.inl d') row) ++ pairCorners rest.1).Perm
        (d' :: (rowCorners row ++ pairCorners rest.1))
      exact (rowCorners_replaceEnd_inl h1).append_right _
    · rcases mem_replaceEnd hk with e | hk'
      · simp at e
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk')
  · by_cases hmm : m = m'
    · subst hmm
      have h0 : occurrences (Sum.inr m) row = 0 := by
        have := h m
        rw [occurrences_cons_self, occurrences_cons_self] at this
        omega
      have hj : joinEnds (Sum.inr m) (Sum.inr m) (row, rest) =
          (row, rest.1, rest.2.1 + 1, rest.2.2) := by
        simp [joinEnds]
      rw [hj]
      refine ⟨fun k => ?_, List.Perm.refl _, rfl, rfl, fun k hk => ?_⟩
      · by_cases hk : k = m
        · subst hk
          exact Or.inl h0
        · have hne' : (Sum.inr m : StringEnd) ≠ Sum.inr k := fun e => hk (Sum.inr.inj e).symm
          have := h k
          rwa [occurrences_cons_of_ne hne', occurrences_cons_of_ne hne'] at this
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)
    · have hne : (Sum.inr m' : StringEnd) ≠ Sum.inr m := fun e => hmm (Sum.inr.inj e).symm
      have h1 : occurrences (Sum.inr m) row = 1 := by
        have := h m
        rw [occurrences_cons_self, occurrences_cons_of_ne hne] at this
        omega
      have h1' : occurrences (Sum.inr m') row = 1 := by
        have := h m'
        rw [occurrences_cons_of_ne hne.symm, occurrences_cons_self] at this
        omega
      have hj : joinEnds (Sum.inr m) (Sum.inr m') (row, rest) =
          (replaceEnd (Sum.inr m') (Sum.inr m) row, rest) := by
        simp [joinEnds, hmm]
      rw [hj]
      refine ⟨fun k => ?_, ?_, length_replaceEnd _ _ _, rfl, fun k hk => ?_⟩
      · show occurrences (Sum.inr k) (replaceEnd (Sum.inr m') (Sum.inr m) row) = 0 ∨
          occurrences (Sum.inr k) (replaceEnd (Sum.inr m') (Sum.inr m) row) = 2
        by_cases hk : k = m
        · subst hk
          rw [occurrences_replaceEnd_new hne, h1, h1']
          exact Or.inr rfl
        · by_cases hk' : k = m'
          · subst hk'
            exact Or.inl (occurrences_replaceEnd_old hne row)
          · have e1 : (Sum.inr k : StringEnd) ≠ Sum.inr m := fun e => hk (Sum.inr.inj e)
            have e2 : (Sum.inr k : StringEnd) ≠ Sum.inr m' := fun e => hk' (Sum.inr.inj e)
            have := h k
            rw [occurrences_cons_of_ne e1.symm, occurrences_cons_of_ne e2.symm] at this
            rwa [occurrences_replaceEnd_of_ne e2 e1]
      · show (rowCorners (replaceEnd (Sum.inr m') (Sum.inr m) row) ++ pairCorners rest.1).Perm
          (rowCorners row ++ pairCorners rest.1)
        rw [rowCorners_replaceEnd_inr]
      · rcases mem_replaceEnd hk with e | hk'
        · rw [e]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk')

/-- A list whose part from place `i` on starts with `t`: erasing place `i` removes `t`, and
there are `i` entries before it. -/
theorem eraseIdx_of_drop {α : Type*} {l : List α} {i : ℕ} {t : α} {r : List α}
    (h : l.drop i = t :: r) :
    l.eraseIdx i = l.take i ++ r ∧ l = l.take i ++ t :: r ∧ (l.take i).length = i := by
  have hr : l.drop (i + 1) = r := by
    rw [← List.tail_drop, h]
    rfl
  have hi : i < l.length := by
    by_contra hi
    rw [List.drop_eq_nil_iff.2 (not_lt.1 hi)] at h
    exact absurd h (by simp)
  refine ⟨by rw [List.eraseIdx_eq_take_drop_succ, hr], by rw [← h, List.take_append_drop], ?_⟩
  rw [List.length_take]
  omega

/-- Attaching an end at place `i` of a line joins it to the end found there, which is taken
off the line. -/
theorem attach_of_drop {t t' : StringEnd} {i : ℕ} {rd : Reading} {r : List StringEnd}
    (h : rd.1.drop i = t' :: r) : attach t i rd = joinEnds t t' (rd.1.take i ++ r, rd.2) := by
  unfold attach
  rw [h, (eraseIdx_of_drop h).1]

/-- A cup at place `i` joins the two ends found there, which are taken off the line. -/
theorem readSlice_cup_of_drop {t t' : StringEnd} {i : ℕ} {rd : Reading} {r : List StringEnd}
    (h : rd.1.drop i = t :: t' :: r) :
    readSlice rd (i, Sum.inl false) = joinEnds t t' (rd.1.take i ++ r, rd.2) := by
  have h1 := eraseIdx_of_drop h
  have h2 : (rd.1.take i ++ t' :: r).drop i = t' :: r := List.drop_left' h1.2.2
  have h3 := eraseIdx_of_drop h2
  rw [List.take_left' h1.2.2] at h3
  simp only [readSlice]
  rw [h, h1.1, h3.1]

/-- The properties of a reading that hold while a network is read: every string without end
points on boxes that has an end on the line has both ends on it and was counted among the caps,
and every end point of the boxes read so far occurs exactly once, on the line or in a pair. -/
structure Consistent (rd : Reading) : Prop where
  names : PairedStrings rd.1
  fresh : ∀ m, Sum.inr m ∈ rd.1 → m < rd.2.2.2.2
  corners : (heldCorners rd).Perm (allCorners rd.2.2.2.1.length)

/-- Attaching an end point of a box at a place of a consistent line: every string still has
both ends on the line, the end point is added to those held by the reading, the line has one
end less, and no new string appears. -/
theorem attach_spec (d : ℕ × ℕ) {i : ℕ} {rd : Reading} (hi : i < rd.1.length)
    (h : PairedStrings rd.1) :
    PairedStrings (attach (Sum.inl d) i rd).1 ∧
      (heldCorners (attach (Sum.inl d) i rd)).Perm (d :: heldCorners rd) ∧
        (attach (Sum.inl d) i rd).1.length + 1 = rd.1.length ∧
          (attach (Sum.inl d) i rd).2.2.2 = rd.2.2.2 ∧
            ∀ m, Sum.inr m ∈ (attach (Sum.inl d) i rd).1 → Sum.inr m ∈ rd.1 := by
  obtain ⟨t', r, hd⟩ : ∃ t' r, rd.1.drop i = t' :: r := by
    cases hd : rd.1.drop i with
    | nil => exact absurd (List.drop_eq_nil_iff.1 hd) (not_le.2 hi)
    | cons t' r => exact ⟨t', r, rfl⟩
  have h1 := eraseIdx_of_drop hd
  have hp : rd.1.Perm (t' :: (rd.1.take i ++ r)) := by
    conv_lhs => rw [h1.2.1]
    exact List.perm_middle
  have hn : PairedStrings (Sum.inl d :: t' :: (rd.1.take i ++ r)) := fun m => by
    rw [occurrences_inr_cons_inl]
    exact h.perm hp m
  obtain ⟨j1, j2, j3, j4, j5⟩ := joinEnds_spec (Sum.inl d) t' (rd.1.take i ++ r) rd.2 hn
  rw [attach_of_drop hd]
  refine ⟨j1, ?_, ?_, j4, fun m hm => ?_⟩
  · refine j2.trans ?_
    show (rowCorners (Sum.inl d :: [t']) ++ (rowCorners (rd.1.take i ++ r) ++
      pairCorners rd.2.1)).Perm (d :: (rowCorners rd.1 ++ pairCorners rd.2.1))
    rw [rowCorners_cons_inl, List.cons_append, ← List.append_assoc, ← rowCorners_append]
    exact ((rowCorners_perm hp).symm.append_right _).cons d
  · rw [j3]
    conv_rhs => rw [h1.2.1]
    simp only [List.length_append, List.length_cons]
    omega
  · rcases List.mem_cons.1 (j5 m hm) with e | hm'
    · simp at e
    · exact hp.mem_iff.2 hm'

/-- The end points of `n + 1` boxes are those of `n` boxes and the four of the box `n`. -/
theorem allCorners_succ (n : ℕ) :
    allCorners (n + 1) = allCorners n ++ [(n, 0), (n, 1), (n, 2), (n, 3)] := by
  simp [allCorners, List.range_succ, List.flatMap_append]

/-- Reading a cup that finds its two ends keeps a reading consistent and takes two ends off
the line. -/
theorem Consistent.cup {rd : Reading} (h : Consistent rd) {i : ℕ} (hi : i + 2 ≤ rd.1.length) :
    Consistent (readSlice rd (i, Sum.inl false)) ∧
      (readSlice rd (i, Sum.inl false)).1.length + 2 = rd.1.length := by
  obtain ⟨t, t', r, hd⟩ : ∃ t t' r, rd.1.drop i = t :: t' :: r := by
    have hl : (rd.1.drop i).length = rd.1.length - i := List.length_drop
    cases hd : rd.1.drop i with
    | nil => rw [hd] at hl; simp at hl; omega
    | cons t r' =>
      cases r' with
      | nil => rw [hd] at hl; simp at hl; omega
      | cons t' r => exact ⟨t, t', r, rfl⟩
  have h1 := eraseIdx_of_drop hd
  have hp : rd.1.Perm (t :: t' :: (rd.1.take i ++ r)) := by
    conv_lhs => rw [h1.2.1]
    exact List.perm_middle.trans (List.perm_middle.cons t)
  obtain ⟨j1, j2, j3, j4, j5⟩ := joinEnds_spec t t' (rd.1.take i ++ r) rd.2 (h.names.perm hp)
  rw [readSlice_cup_of_drop hd]
  refine ⟨⟨j1, fun m hm => ?_, ?_⟩, ?_⟩
  · rw [j4]
    exact h.fresh m (hp.mem_iff.2 (j5 m hm))
  · rw [j4]
    refine (j2.trans ?_).trans h.corners
    show (rowCorners [t, t'] ++ (rowCorners (rd.1.take i ++ r) ++ pairCorners rd.2.1)).Perm
      (rowCorners rd.1 ++ pairCorners rd.2.1)
    rw [← List.append_assoc, ← rowCorners_append]
    exact (rowCorners_perm hp).symm.append_right _
  · rw [j3]
    conv_rhs => rw [h1.2.1]
    simp only [List.length_append, List.length_cons]
    omega

/-- Reading a cap keeps a reading consistent and puts two ends on the line. -/
theorem Consistent.cap {rd : Reading} (h : Consistent rd) (i : ℕ) :
    Consistent (readSlice rd (i, Sum.inl true)) ∧
      (readSlice rd (i, Sum.inl true)).1.length = rd.1.length + 2 := by
  have hp : (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i).Perm
      (Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1) := by
    refine (List.perm_middle.trans (List.perm_middle.cons _)).trans ?_
    rw [List.take_append_drop]
  have h0 : occurrences (Sum.inr rd.2.2.2.2) rd.1 = 0 :=
    occurrences_eq_zero.2 fun hm => lt_irrefl _ (h.fresh _ hm)
  refine ⟨⟨fun m => ?_, fun m hm => ?_, ?_⟩, ?_⟩
  · show occurrences (Sum.inr m)
        (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i) = 0 ∨
      occurrences (Sum.inr m)
        (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i) = 2
    rw [occurrences_perm hp]
    by_cases hm : m = rd.2.2.2.2
    · subst hm
      rw [occurrences_cons_self, occurrences_cons_self, h0]
      exact Or.inr rfl
    · have hne : (Sum.inr rd.2.2.2.2 : StringEnd) ≠ Sum.inr m := fun e => hm (Sum.inr.inj e).symm
      rw [occurrences_cons_of_ne hne, occurrences_cons_of_ne hne]
      exact h.names m
  · have hm' : Sum.inr m ∈ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1 := hp.mem_iff.1 hm
    show m < rd.2.2.2.2 + 1
    rcases List.mem_cons.1 hm' with e | hm'
    · rw [Sum.inr.inj e]
      exact Nat.lt_succ_self _
    · rcases List.mem_cons.1 hm' with e | hm'
      · rw [Sum.inr.inj e]
        exact Nat.lt_succ_self _
      · exact (h.fresh m hm').trans (Nat.lt_succ_self _)
  · refine List.Perm.trans ?_ h.corners
    show (rowCorners (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i) ++
      pairCorners rd.2.1).Perm (rowCorners rd.1 ++ pairCorners rd.2.1)
    exact (rowCorners_perm hp).append_right _
  · show (rd.1.take i ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: rd.1.drop i).length = _
    rw [hp.length_eq]
    rfl

/-- Reading a box that finds its two ends keeps a reading consistent, with one box more, and
keeps the number of ends on the line. -/
theorem Consistent.box {rd : Reading} (h : Consistent rd) (b : Bool) {i : ℕ}
    (hi : i + 2 ≤ rd.1.length) :
    Consistent (readBox b i rd) ∧ (readBox b i rd).1.length = rd.1.length := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := attach_spec (rd.2.2.2.1.length, 0) (i := i) (rd := rd)
    (by omega) h.names
  obtain ⟨b1, b2, b3, b4, b5⟩ := attach_spec (rd.2.2.2.1.length, 3) (i := i)
    (rd := attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd) (by omega) a1
  set rd2 := attach (Sum.inl (rd.2.2.2.1.length, 3)) i
    (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd) with hrd2
  have hbox : readBox b i rd = (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i, rd2.2.1, rd2.2.2.1,
      rd2.2.2.2.1 ++ [b], rd2.2.2.2.2) := rfl
  have hp : (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i).Perm
      (Sum.inl (rd.2.2.2.1.length, 1) :: Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1) := by
    refine (List.perm_middle.trans (List.perm_middle.cons _)).trans ?_
    rw [List.take_append_drop]
  have h4 : rd2.2.2.2 = rd.2.2.2 := b4.trans a4
  rw [hbox]
  refine ⟨⟨fun m => ?_, fun m hm => ?_, ?_⟩, ?_⟩
  · show occurrences (Sum.inr m) (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i) = 0 ∨
      occurrences (Sum.inr m) (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i) = 2
    rw [occurrences_perm hp, occurrences_inr_cons_inl, occurrences_inr_cons_inl]
    exact b1 m
  · have hm' := hp.mem_iff.1 hm
    show m < rd2.2.2.2.2
    rw [h4]
    rcases List.mem_cons.1 hm' with e | hm'
    · simp at e
    · rcases List.mem_cons.1 hm' with e | hm'
      · simp at e
      · exact h.fresh m (a5 m (b5 m hm'))
  · show (rowCorners (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i) ++ pairCorners rd2.2.1).Perm
      (allCorners (rd2.2.2.2.1 ++ [b]).length)
    rw [h4, List.length_append, List.length_singleton, allCorners_succ]
    have e1 : (rowCorners (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
        Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i) ++ pairCorners rd2.2.1).Perm
        ((rd.2.2.2.1.length, 1) :: (rd.2.2.2.1.length, 2) :: heldCorners rd2) :=
      (rowCorners_perm hp).append_right _
    have e2 : (heldCorners rd2).Perm
        ((rd.2.2.2.1.length, 3) :: (rd.2.2.2.1.length, 0) :: allCorners rd.2.2.2.1.length) :=
      b2.trans ((a2.trans (h.corners.cons _)).cons _)
    refine (e1.trans ((e2.cons _).cons _)).trans ?_
    refine List.Perm.trans ?_ List.perm_append_comm
    show ([(rd.2.2.2.1.length, 1), (rd.2.2.2.1.length, 2), (rd.2.2.2.1.length, 3)] ++
      ([(rd.2.2.2.1.length, 0)] ++ allCorners rd.2.2.2.1.length)).Perm
      ([(rd.2.2.2.1.length, 0)] ++ ([(rd.2.2.2.1.length, 1), (rd.2.2.2.1.length, 2),
        (rd.2.2.2.1.length, 3)] ++ allCorners rd.2.2.2.1.length))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · show (rd2.1.take i ++ Sum.inl (rd.2.2.2.1.length, 1) ::
      Sum.inl (rd.2.2.2.1.length, 2) :: rd2.1.drop i).length = _
    rw [hp.length_eq]
    simp only [List.length_cons]
    omega

/-- Reading a slice that fits below the line keeps a reading consistent, and the number of
ends on the line changes as the number of end points does. -/
theorem Consistent.readSlice {rd : Reading} (h : Consistent rd) {s : Bool} {g : Slice Label}
    (hg : g.Fits s rd.1.length) :
    Consistent (readSlice rd g) ∧ (readSlice rd g).1.length = rd.1.length - g.top + g.bot := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · have hi : i + 2 ≤ rd.1.length := hg
    obtain ⟨h1, h2⟩ := h.cup hi
    refine ⟨h1, ?_⟩
    show _ = rd.1.length - 2 + 0
    omega
  · obtain ⟨h1, h2⟩ := h.cap i
    refine ⟨h1, ?_⟩
    show _ = rd.1.length - 0 + 2
    omega
  · cases x
    · have hi : i + 2 ≤ rd.1.length := hg.1
      obtain ⟨h1, h2⟩ := h.box true hi
      refine ⟨h1, ?_⟩
      show (readBox true i rd).1.length = rd.1.length - 2 + 2
      omega
    · have hi : i + 2 ≤ rd.1.length := hg.1
      obtain ⟨h1, h2⟩ := h.box false hi
      refine ⟨h1, ?_⟩
      show (readBox false i rd).1.length = rd.1.length - 2 + 2
      omega

/-- Reading slices that fit one below the other keeps a reading consistent, and the line ends
with as many ends as the list of slices has lower end points. -/
theorem Consistent.foldl {s : Bool} :
    ∀ (w : List (Slice Label)) {a b : ℕ} {rd : Reading}, Consistent rd → rd.1.length = a →
      Valid s a w b →
        Consistent (w.foldl BMW.readSlice rd) ∧ (w.foldl BMW.readSlice rd).1.length = b
  | [], a, b, rd, h, ha, hw => ⟨h, ha.trans hw⟩
  | g :: w, a, b, rd, h, ha, hw => by
    subst ha
    obtain ⟨h1, h2⟩ := h.readSlice hw.1
    exact Consistent.foldl w h1 h2 hw.2

/-- The reading to which nothing has been read is consistent. -/
theorem consistent_nil : Consistent ([], [], 0, [], 0) :=
  ⟨fun _ => Or.inl rfl, fun _ hm => absurd hm (by simp), List.Perm.refl _⟩

/-- Reading a list of slices that starts and ends without end points leaves no end on the line,
and every end point of its boxes is in exactly one pair. -/
theorem pairCorners_foldl_readSlice {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    (w.foldl readSlice ([], [], 0, [], 0)).1 = [] ∧
      (pairCorners (w.foldl readSlice ([], [], 0, [], 0)).2.1).Perm
        (allCorners (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length) := by
  obtain ⟨h1, h2⟩ := Consistent.foldl w consistent_nil rfl h
  have h0 := List.length_eq_zero_iff.1 h2
  refine ⟨h0, ?_⟩
  have := h1.corners
  unfold heldCorners at this
  rwa [h0] at this

/-- Reading a list of slices that fit one below the other, from no end points to `b` end
points, leaves `b` ends on the line: no slice is skipped. -/
theorem length_foldl_readSlice {s : Bool} {w : List (Slice Label)} {b : ℕ} (h : Valid s 0 w b) :
    (w.foldl readSlice ([], [], 0, [], 0)).1.length = b :=
  (Consistent.foldl w consistent_nil rfl h).2

/-- The code read off a closed network has exactly as many crossings as the network has boxes,
so that it is the code without components only for a network without boxes and closed
strings. -/
theorem numCrossings_diagramOfWord {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    (diagramOfWord w).numCrossings = boxCount w := by
  have hv : Valid false 0 w 0 ∨ Valid true 0 w 0 := by
    cases s
    · exact Or.inl h
    · exact Or.inr h
  unfold diagramOfWord
  rw [dif_pos hv]
  show (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length = boxCount w
  rw [foldl_readSlice_flags]
  simp

/-- The code read off a closed network with a box is not the code without components, the
value for a list of slices that is not a closed network. -/
theorem diagramOfWord_ne_circles_zero {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (hw : boxCount w ≠ 0) : diagramOfWord w ≠ circles 0 := fun e =>
  hw ((numCrossings_diagramOfWord h).symm.trans (congrArg PD.numCrossings e))

/-- The number of boxes of a network. -/
def numBoxes {s : Bool} {a b : ℕ} : TangleB Label s a b → ℕ :=
  Quot.lift (fun w => boxCount w.1) fun _ _ h => boxCount_step h

/-- A code with a crossing is not a code of the empty network. -/
theorem closure_not_mem_linkDiagrams_one (l : Label 2) :
    diagramOfWord (closureWord l) ∉ linkDiagrams (1 : TangleB Label false 0 0) := by
  rintro ⟨w, h, hw, hD⟩
  have h0 : boxCount w = 0 := congrArg numBoxes hw
  have h1 := numCrossings_diagramOfWord_le w
  rw [← hD, h0] at h1
  revert h1
  cases l <;> decide

/-- Two lists of slices of one network, which differ by the heights of two distant boxes, give
codes that differ by the numbering of the crossings. -/
theorem diagramOfWord_exchange_iso :
    (diagramOfWord [Slice.cap 0, Slice.cap 2, Slice.box 0 Label.R, Slice.box 2 Label.Q,
        Slice.cup 2, Slice.cup 0]).Iso
      (diagramOfWord [Slice.cap 0, Slice.cap 2, Slice.box 2 Label.Q, Slice.box 0 Label.R,
        Slice.cup 2, Slice.cup 0]) := by
  decide

/-- The row of elementary pieces of a sliced link diagram drawn by a slice below `c` end
points: vertical strands, and a minimum for a cup, a maximum for a cap, the positive crossing
for `R` and the negative crossing for `Q`. -/
def rowOfSlice (c : ℕ) : Slice Label → List Elementary
  | (i, Sum.inl false) => List.replicate i Elementary.id ++ Elementary.min ::
      List.replicate (c - i - 2) Elementary.id
  | (i, Sum.inl true) => List.replicate i Elementary.id ++ Elementary.max ::
      List.replicate (c - i) Elementary.id
  | (i, Sum.inr ⟨_, Label.R⟩) => List.replicate i Elementary.id ++ Elementary.crossPos ::
      List.replicate (c - i - 2) Elementary.id
  | (i, Sum.inr ⟨_, Label.Q⟩) => List.replicate i Elementary.id ++ Elementary.crossNeg ::
      List.replicate (c - i - 2) Elementary.id

/-- The sliced link diagram drawn by a list of slices below `c` end points. -/
def slicedOfWord : ℕ → List (Slice Label) → List (List Elementary)
  | _, [] => []
  | c, g :: w => rowOfSlice c g :: slicedOfWord (c - g.top + g.bot) w

/-- The code read off a closed network is, up to a relabelling, the code of the sliced link
diagram that the network draws when `R` is the positive crossing and `Q` the negative one. -/
theorem diagramOfWord_iso_toPD :
    ∀ w ∈ [loopWord, loopWord ++ loopWord, closureWord Label.R, closureWord Label.Q,
      closureWord₂ Label.R Label.R, closureWord₂ Label.R Label.Q, trefoilWord,
      [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.box 1 Label.Q, Slice.cup 2, Slice.cup 1,
        Slice.cup 0],
      [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 4, Slice.box 2 Label.R, Slice.cup 1,
        Slice.cup 2, Slice.cup 1, Slice.cup 0]],
      (Sliced.toPD (slicedOfWord 0 w)).Iso (diagramOfWord w) := by
  decide +kernel

/-- The closure of two boxes on two strings is a closed network whose outer region is not
shaded. -/
theorem valid_closureWord₂ (l l' : Label 2) : Valid false 0 (closureWord₂ l l') 0 := by
  cases l <;> cases l' <;> decide

/-- The closure of three boxes labelled `R` on two strings is a closed network whose outer
region is not shaded. -/
theorem valid_trefoilWord : Valid false 0 trefoilWord 0 := by
  decide

/-- The link diagram of the closure of two boxes labelled `R`, one above the other: two
crossings, the lower end points of the upper box joined to the upper end points of the lower
one, the same strand over at both.  It is a planar diagram of the Hopf link: two components, and
no second Reidemeister move turns it into two circles. -/
theorem linkDiagrams_closure_R_R :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (closureWord₂ Label.R Label.R) (valid_closureWord₂ _ _)),
      D.codeList = [2, 5, 4, 7, 6, 1, 0, 3, 2, 1, 1] ∧ D.numComponentsB = 2 ∧ D.IsPlanar ∧
        ¬ PD.IsOmega2 (circles 2) D :=
  ⟨_, ⟨_, valid_closureWord₂ _ _, rfl, rfl⟩, by decide, by decide, by decide, by decide⟩

/-- The link diagram of the closure of `R` above `Q`: the same two crossings and four arcs as
for `R` above `R`, with the other strand over at the lower crossing.  The two crossings bound a
face with two sides and one strand is over at both, so a second Reidemeister move turns the
diagram into two circles: on two strings `Q` undoes `R`.  The same holds for `Q` above `R`. -/
theorem linkDiagrams_closure_R_Q :
    (∃ D ∈ linkDiagrams (TangleB.ofWord (closureWord₂ Label.R Label.Q) (valid_closureWord₂ _ _)),
      D.codeList = [2, 5, 4, 7, 6, 1, 0, 3, 2, 1, 0] ∧ PD.IsOmega2 (circles 2) D) ∧
    ∃ D ∈ linkDiagrams (TangleB.ofWord (closureWord₂ Label.Q Label.R) (valid_closureWord₂ _ _)),
      D.codeList = [2, 5, 4, 7, 6, 1, 0, 3, 2, 0, 1] ∧ PD.IsOmega2 (circles 2) D :=
  ⟨⟨_, ⟨_, valid_closureWord₂ _ _, rfl, rfl⟩, by decide, by decide⟩,
    ⟨_, ⟨_, valid_closureWord₂ _ _, rfl, rfl⟩, by decide, by decide⟩⟩

/-- The link diagram of the closure of three boxes labelled `R`: three crossings in a row, a
planar diagram of a knot, the trefoil; it is the code that `Diagram.Sliced.toPD` reads off the
same picture with three positive crossings, up to a relabelling. -/
theorem linkDiagrams_trefoil :
    ∃ D ∈ linkDiagrams (TangleB.ofWord trefoilWord valid_trefoilWord),
      D.codeList = [3, 9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6, 1, 1, 1] ∧ D.numComponentsB = 1 ∧
        D.IsPlanar ∧ (Sliced.toPD (slicedOfWord 0 trefoilWord)).Iso D :=
  ⟨_, ⟨_, valid_trefoilWord, rfl, rfl⟩, by decide, by decide, by decide, by decide +kernel⟩

/-! ### General properties of the link diagrams of a closed network

From here on the tests rest on the comparison of the reading with the strand states of a list of
slices (`Canon.Lemmas.BMWPlanar.CodeMoves`). -/

/-- Every closed network has a link diagram: the code read off any of its lists of slices. -/
theorem linkDiagrams_nonempty {s : Bool} (T : TangleB Label s 0 0) :
    (linkDiagrams T).Nonempty := by
  obtain ⟨⟨w, h⟩, rfl⟩ := Quot.exists_rep T
  exact ⟨diagramOfWord w, w, h, rfl, rfl⟩

/-- One isotopy move of lists of slices changes the code by a relabelling. -/
theorem diagramOfWord_iso_of_step {s : Bool} {w w' : List (Slice Label)} (h : Valid s 0 w 0)
    (h' : Valid s 0 w' 0) (hs : Step (fun _ => True) w w') :
    (diagramOfWord w).Iso (diagramOfWord w') := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := hs
  rcases hl with ⟨hl, rfl⟩ | hl | hl
  · rw [List.append_nil]
    exact diagramOfWord_snake hl h
  · exact diagramOfWord_exchange hl h
  · exact diagramOfWord_rotation hl h h'

/-- The link diagram of a closed network is well defined: any two of its codes, read off two
lists of slices of the network, differ by a relabelling of the crossings and of their darts. -/
theorem iso_of_mem_linkDiagrams {s : Bool} {T : TangleB Label s 0 0} {D D' : PD}
    (hD : D ∈ linkDiagrams T) (hD' : D' ∈ linkDiagrams T) : D.Iso D' := by
  obtain ⟨w, h, rfl, rfl⟩ := hD
  obtain ⟨w', h', e, rfl⟩ := hD'
  have key : ∀ a b : { w : List (Slice Label) // Valid s 0 w 0 },
      Relation.EqvGen (fun x y : { w : List (Slice Label) // Valid s 0 w 0 } =>
        Step (fun _ => True) x.1 y.1) a b → (diagramOfWord a.1).Iso (diagramOfWord b.1) := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact diagramOfWord_iso_of_step x.2 y.2 hxy
    | refl x => exact PD.Iso.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key ⟨w, h⟩ ⟨w', h'⟩ (Quot.eqvGen_exact e.symm)

/-- Every code of a closed network is planar: it is the code of a diagram on the sphere. -/
theorem isPlanar_of_mem_linkDiagrams {s : Bool} {T : TangleB Label s 0 0} {D : PD}
    (hD : D ∈ linkDiagrams T) : D.IsPlanar := by
  obtain ⟨w, h, rfl, rfl⟩ := hD
  exact isPlanar_diagramOfWord h

/-- The arcs of the code of a closed network are the strings of the network: the arc at an end
point of a box ends at the end point that is paired with it in the reading of the network. -/
theorem edge_diagramOfWord {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (d : (diagramOfWord w).Dart) :
    ∃ p ∈ (w.foldl readSlice ([], [], 0, [], 0)).2.1,
      (p.1 = ((d.1 : ℕ), d.2.val) ∧
        p.2 = ((((diagramOfWord w).edge d).1 : ℕ), ((diagramOfWord w).edge d).2.val)) ∨
      (p.2 = ((d.1 : ℕ), d.2.val) ∧
        p.1 = ((((diagramOfWord w).edge d).1 : ℕ), ((diagramOfWord w).edge d).2.val)) := by
  have hv : Valid false 0 w 0 ∨ Valid true 0 w 0 := by
    cases s
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨-, hp⟩ := pairCorners_foldl_readSlice h
  have hne := partner_ne_of_valid h
  revert d
  generalize hD : diagramOfWord w = D
  unfold diagramOfWord at hD
  rw [dif_pos hv] at hD
  subst hD
  intro d
  have key : ∀ (n : ℕ) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (d : Fin n × ZMod 4),
      (pairCorners pairs).Perm (allCorners n) → partner n pairs d ≠ d →
      ∃ p ∈ pairs, (p.1 = ((d.1 : ℕ), d.2.val) ∧
          p.2 = (((partner n pairs d).1 : ℕ), (partner n pairs d).2.val)) ∨
        (p.2 = ((d.1 : ℕ), d.2.val) ∧
          p.1 = (((partner n pairs d).1 : ℕ), (partner n pairs d).2.val)) := by
    clear hne hp d
    intro n pairs d hp hne'
    cases hf : pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) with
    | none =>
      refine absurd ?_ hne'
      show (match pairs.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) with
        | none => d
        | some p =>
          if p.1 = (d.1.1, d.2.val) then
            if h : p.2.1 < n then (⟨p.2.1, h⟩, (p.2.2 : ZMod 4)) else d
          else
            if h : p.1.1 < n then (⟨p.1.1, h⟩, (p.1.2 : ZMod 4)) else d) = d
      rw [hf]
    | some p =>
      have hmem : p ∈ pairs := List.mem_of_find?_eq_some hf
      have hpred : p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val) := by
        simpa using List.find?_some hf
      have hc1 : p.1.1 < n ∧ p.1.2 < 4 :=
        mem_allCorners.1 (hp.mem_iff.1 (List.mem_flatMap.2 ⟨p, hmem, by simp⟩))
      have hc2 : p.2.1 < n ∧ p.2.2 < 4 :=
        mem_allCorners.1 (hp.mem_iff.1 (List.mem_flatMap.2 ⟨p, hmem, by simp⟩))
      refine ⟨p, hmem, ?_⟩
      rw [partner_of_find hf]
      by_cases h1 : p.1 = (d.1.1, d.2.val)
      · rw [if_pos h1, dif_pos hc2.1]
        exact Or.inl ⟨h1, Prod.ext rfl (by
          show p.2.2 = ((p.2.2 : ℕ) : ZMod 4).val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc2.2])⟩
      · rw [if_neg h1, dif_pos hc1.1]
        exact Or.inr ⟨hpred.resolve_left h1, Prod.ext rfl (by
          show p.1.2 = ((p.1.2 : ℕ) : ZMod 4).val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc1.2])⟩
  exact key _ _ d hp (hne d)

/-- Every code of a closed network has one crossing for every box of the network. -/
theorem numCrossings_of_mem_linkDiagrams {s : Bool} {T : TangleB Label s 0 0} {D : PD}
    (hD : D ∈ linkDiagrams T) : D.numCrossings = numBoxes T := by
  obtain ⟨w, h, rfl, rfl⟩ := hD
  exact numCrossings_diagramOfWord h

/-- Relation (iii) for link diagrams: where a box has its two right end points joined, anywhere
in a closed network, its crossing is a curl, positive for `R` and negative for `Q`: the network
without the three slices has a link diagram from which one of the network is got by adding that
curl. -/
theorem exists_addsCurl_linkDiagrams {s : Bool} {u v : List (Slice Label)} (l : Label 2) (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ v) h0),
      ∃ D' ∈ linkDiagrams
          (TangleB.ofWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v) h),
        PD.AddsCurl (decide (l = Label.R)) D D' :=
  ⟨_, ⟨_, h0, rfl, rfl⟩, _, ⟨_, h, rfl, rfl⟩, diagramOfWord_curl_right l i h h0⟩

/-- Relation (i), first half, for link diagrams: a half turn of a box, anywhere in a closed
network, changes the link diagram by a relabelling only. -/
theorem exists_iso_halfTurn_linkDiagrams {s : Bool} {u v : List (Slice Label)} (l : Label 2)
    (i : ℕ) (h : Valid s 0 (u ++ [Slice.box i l] ++ v) 0)
    (h' : Valid s 0 (u ++ (halfTurn l).map (Slice.shift i) ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.box i l] ++ v) h),
      ∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ (halfTurn l).map (Slice.shift i) ++ v) h'),
        D.Iso D' :=
  ⟨_, ⟨_, h, rfl, rfl⟩, _, ⟨_, h', rfl, rfl⟩, diagramOfWord_halfTurn l i h h'⟩

/-- Relation (i), second half, for link diagrams: two boxes with different labels, one above the
other anywhere in a closed network, are two crossings that bound a face with two sides, one
strand being over at both: the network without the two boxes has a link diagram from which one
of the network is got by adding that bigon. -/
theorem exists_addsBigon_linkDiagrams {s : Bool} {u v : List (Slice Label)} {l l' : Label 2}
    (hl : l ≠ l') (i : ℕ) (h : Valid s 0 (u ++ [Slice.box i l, Slice.box i l'] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ v) h0),
      ∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.box i l, Slice.box i l'] ++ v) h),
        PD.AddsBigon D D' :=
  ⟨_, ⟨_, h0, rfl, rfl⟩, _, ⟨_, h, rfl, rfl⟩, diagramOfWord_box_box hl i h h0⟩

/-- Relation (ii) for link diagrams: two boxes with different labels side by side, with their
inner upper end points joined and their inner lower end points joined, anywhere in a closed
network, are two crossings that bound a face with two sides: the network with a cup above a cap
in their place has a link diagram from which one of the network is got by adding that bigon. -/
theorem exists_addsBigon_beside_linkDiagrams {s : Bool} {u v : List (Slice Label)}
    {l l' : Label 2} (hl : l ≠ l') (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.box (i + 2) l',
      Slice.cup (i + 1)] ++ v) 0)
    (h' : Valid s 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.cup i, Slice.cap i] ++ v) h'),
      ∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.cap (i + 1), Slice.box i l,
          Slice.box (i + 2) l', Slice.cup (i + 1)] ++ v) h),
        PD.AddsBigon D D' :=
  ⟨_, ⟨_, h', rfl, rfl⟩, _, ⟨_, h, rfl, rfl⟩, diagramOfWord_beside hl i h h'⟩

/-- Relation (v) for link diagrams: a closed network with a box `R` has a link diagram with a
crossing whose change gives a link diagram of the network with the box `Q` in its place, and
whose two smoothings give link diagrams of the network without the box and of the network with
the cup above the cap in its place, up to relabellings: the four diagrams of Kauffman's
relation. -/
theorem exists_skein_linkDiagrams {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.box i Label.R] ++ v) 0)
    (hQ : Valid s 0 (u ++ [Slice.box i Label.Q] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0)
    (hinf : Valid s 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.box i Label.R] ++ v) h), ∃ c : D.Crossing,
      (∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.box i Label.Q] ++ v) hQ),
        (D.crossingChange c).Iso D') ∧
      (∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ v) h0), (D.resolve c false).Iso D') ∧
      ∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.cup i, Slice.cap i] ++ v) hinf),
        (D.resolve c true).Iso D' := by
  obtain ⟨c, h1, h2, h3⟩ := diagramOfWord_skein i h hQ h0 hinf
  exact ⟨_, ⟨_, h, rfl, rfl⟩, c, ⟨_, ⟨_, hQ, rfl, rfl⟩, h1⟩, ⟨_, ⟨_, h0, rfl, rfl⟩, h2⟩,
    ⟨_, ⟨_, hinf, rfl, rfl⟩, h3⟩⟩

/-- A closed string without boxes, anywhere in a closed network, is one more component without
crossings of the link diagram. -/
theorem exists_iso_addLoop_linkDiagrams {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap i, Slice.cup i] ++ v) 0) (h0 : Valid s 0 (u ++ v) 0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord (u ++ v) h0),
      ∃ D' ∈ linkDiagrams (TangleB.ofWord (u ++ [Slice.cap i, Slice.cup i] ++ v) h),
        D'.Iso D.addLoop :=
  ⟨_, ⟨_, h0, rfl, rfl⟩, _, ⟨_, h, rfl, rfl⟩, diagramOfWord_loop i h h0⟩

/-- Relation (iv) for link diagrams: its two sides, anywhere in a closed network, have link
diagrams that differ by a third Reidemeister move. -/
theorem exists_isOmega3_linkDiagrams {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.box i Label.Q, Slice.cap (i + 3), Slice.box (i + 2) Label.Q,
      Slice.cup (i + 1), Slice.box i Label.R] ++ v) 0)
    (h' : Valid s 0 (u ++ [Slice.cap (i + 3), Slice.box (i + 2) Label.Q, Slice.cup (i + 1),
      Slice.box i Label.R, Slice.cap (i + 3), Slice.box (i + 2) Label.R, Slice.cup (i + 1)] ++ v)
      0) :
    ∃ D ∈ linkDiagrams (TangleB.ofWord _ h), ∃ D' ∈ linkDiagrams (TangleB.ofWord _ h'),
      D.IsOmega3 D' :=
  ⟨_, ⟨_, h, rfl, rfl⟩, _, ⟨_, h', rfl, rfl⟩, diagramOfWord_triangle i h h'⟩

/-! ### Closed strings, merged strings, boxes away from the left edge -/

/-- Two closed strings, one inside the other. -/
def nestedWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0]

/-- A box at the third place whose upper end points are joined by a cap and whose lower end
points are joined through a zigzag, beside a closed string inside a zigzag, all inside a closed
string. -/
def mixedWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 4, Slice.box 2 Label.R, Slice.cup 1,
    Slice.cup 2, Slice.cup 1, Slice.cup 0]

/-- A box labelled `Q` at the second place inside a closed string: the outer region of this
network is shaded. -/
def shadedWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.box 1 Label.Q, Slice.cup 2, Slice.cup 1,
    Slice.cup 0]

/-- Two boxes side by side, each with its upper end points joined and its lower end points
joined, the box labelled `R` on the left above the box labelled `Q` on the right. -/
def besideWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 2, Slice.box 0 Label.R, Slice.box 2 Label.Q, Slice.cup 2, Slice.cup 0]

/-- The same two boxes, the one on the right above the one on the left. -/
def besideWord' : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 2, Slice.box 2 Label.Q, Slice.box 0 Label.R, Slice.cup 2, Slice.cup 0]

/-- The link diagrams of networks without boxes: one closed string is a circle, and two closed
strings, nested or side by side, are two circles. -/
theorem linkDiagrams_loops :
    (∀ h : Valid false 0 loopWord 0,
        diagramOfWord loopWord ∈ linkDiagrams (TangleB.ofWord loopWord h)) ∧
      (∀ h : Valid false 0 nestedWord 0,
        diagramOfWord nestedWord ∈ linkDiagrams (TangleB.ofWord nestedWord h)) ∧
      (∀ h : Valid false 0 loopWord 0, diagramOfWord (loopWord ++ loopWord) ∈
        linkDiagrams (TangleB.ofWord loopWord h * TangleB.ofWord loopWord h)) ∧
      Valid false 0 loopWord 0 ∧ Valid false 0 nestedWord 0 ∧
      (diagramOfWord loopWord).codeList = [0, 0] ∧
      (diagramOfWord nestedWord).codeList = [0, 0, 0] ∧
      (diagramOfWord (loopWord ++ loopWord)).codeList = [0, 0, 0] :=
  ⟨fun h => ⟨_, h, rfl, rfl⟩, fun h => ⟨_, h, rfl, rfl⟩, fun h => ⟨_, h.append h, rfl, rfl⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A link diagram read through caps and cups that merge strings, with a box away from the left
edge: the one crossing has its upper darts joined and its lower darts joined, and there are two
components without crossings. -/
theorem linkDiagrams_mixed :
    (∀ h : Valid false 0 mixedWord 0,
        diagramOfWord mixedWord ∈ linkDiagrams (TangleB.ofWord mixedWord h)) ∧
      Valid false 0 mixedWord 0 ∧
      (diagramOfWord mixedWord).codeList = [1, 3, 2, 1, 0, 1, 0, 0] ∧
      (diagramOfWord mixedWord).numComponentsB = 3 :=
  ⟨fun h => ⟨_, h, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- A link diagram of a network whose outer region is shaded: a curl at a box labelled `Q`
inside a circle. -/
theorem linkDiagrams_shaded :
    (∀ h : Valid true 0 shadedWord 0,
        diagramOfWord shadedWord ∈ linkDiagrams (TangleB.ofWord shadedWord h)) ∧
      Valid true 0 shadedWord 0 ∧
      (diagramOfWord shadedWord).codeList = [1, 1, 0, 3, 2, 0, 0] ∧
      (diagramOfWord shadedWord).numComponentsB = 2 :=
  ⟨fun h => ⟨_, h, rfl, rfl⟩, by decide, by decide, by decide⟩

/-- Two lists of slices of one network, which differ by the heights of two distant boxes: both
codes are link diagrams of the network, they number the crossings differently, and they differ
by a relabelling. -/
theorem linkDiagrams_exchange :
    (∀ (h : Valid false 0 besideWord 0) (h' : Valid false 0 besideWord' 0),
        TangleB.ofWord besideWord h = TangleB.ofWord besideWord' h' ∧
        diagramOfWord besideWord ∈ linkDiagrams (TangleB.ofWord besideWord h) ∧
        diagramOfWord besideWord' ∈ linkDiagrams (TangleB.ofWord besideWord h)) ∧
      Valid false 0 besideWord 0 ∧ Valid false 0 besideWord' 0 ∧
      (diagramOfWord besideWord).codeList = [2, 3, 2, 1, 0, 7, 6, 5, 4, 1, 0] ∧
      (diagramOfWord besideWord').codeList = [2, 3, 2, 1, 0, 7, 6, 5, 4, 0, 1] ∧
      (diagramOfWord besideWord).Iso (diagramOfWord besideWord') := by
  refine ⟨fun h h' => ?_, by decide, by decide, by decide, by decide, by decide⟩
  have e : TangleB.ofWord besideWord h = TangleB.ofWord besideWord' h' :=
    TangleB.ofWord_eq_of_step _ _ ⟨[Slice.cap 0, Slice.cap 2], [Slice.cup 2, Slice.cup 0],
      [Slice.box 0 Label.R, Slice.box 2 Label.Q], [Slice.box 2 Label.Q, Slice.box 0 Label.R],
      rfl, rfl, Or.inr (Or.inl ⟨Slice.box 0 Label.R, Sum.inr ⟨2, Label.Q⟩, 0, rfl, rfl⟩)⟩
  exact ⟨e, ⟨_, h, rfl, rfl⟩, ⟨_, h', e.symm, rfl⟩⟩

/-- The closure of a box is the circle with a curl added, positive for `R` and negative for
`Q`, and the closures of `R` above `Q` and of `Q` above `R` have the other strand over at the
second crossing than the closure of `R` above `R`. -/
theorem linkDiagrams_closure_curl :
    (∀ (l : Label 2) (h : Valid false 0 (closureWord l) 0),
        diagramOfWord (closureWord l) ∈ linkDiagrams (TangleB.ofWord (closureWord l) h)) ∧
      PD.AddsCurl true (diagramOfWord loopWord) (diagramOfWord (closureWord Label.R)) ∧
      PD.AddsCurl false (diagramOfWord loopWord) (diagramOfWord (closureWord Label.Q)) ∧
      (diagramOfWord (closureWord₂ Label.R Label.Q)).codeList =
        [2, 5, 4, 7, 6, 1, 0, 3, 2, 1, 0] ∧
      (diagramOfWord (closureWord₂ Label.Q Label.R)).codeList =
        [2, 5, 4, 7, 6, 1, 0, 3, 2, 0, 1] := by
  refine ⟨fun l h => ⟨_, h, rfl, rfl⟩, ?_, ?_, by decide, by decide⟩
  · exact diagramOfWord_curl_right (s := false) (u := [Slice.cap 0]) (v := [Slice.cup 0])
      Label.R 0 (by decide) (by decide)
  · exact diagramOfWord_curl_right (s := false) (u := [Slice.cap 0]) (v := [Slice.cup 0])
      Label.Q 0 (by decide) (by decide)

/-- A closed string with a zigzag: the cup in the middle joins two different strings. -/
def zigzagWord : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 2, Slice.cup 1, Slice.cup 0]

/-- A zigzag in a closed string: the list of slices with the zigzag and the list without it
are one network, and the code read off either is a circle: a cup that joins two different
strings makes one string of them. -/
theorem linkDiagrams_zigzag :
    (∀ (h : Valid false 0 zigzagWord 0) (h' : Valid false 0 loopWord 0),
        TangleB.ofWord zigzagWord h = TangleB.ofWord loopWord h' ∧
        diagramOfWord zigzagWord ∈ linkDiagrams (TangleB.ofWord loopWord h')) ∧
      Valid false 0 zigzagWord 0 ∧
      (diagramOfWord zigzagWord).codeList = [0, 0] ∧
      (diagramOfWord zigzagWord).numComponentsB = 1 := by
  refine ⟨fun h h' => ?_, by decide, by decide, by decide⟩
  have e : TangleB.ofWord zigzagWord h = TangleB.ofWord loopWord h' :=
    TangleB.ofWord_eq_of_step _ _ ⟨[Slice.cap 0], [Slice.cup 0], [Slice.cap 2, Slice.cup 1], [],
      rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩
  exact ⟨e, ⟨_, h, e, rfl⟩⟩

/-- The closure on three strings of the box `R` on the first two strings above the box `l`
turned by a quarter turn on the last two: the turned box stands between a cap on its right and
a cup on its left, as the boxes at the odd positions of `PlanarAlgebraB.BMW.place` do. -/
def quarterWord (l : Label 2) : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.box 0 Label.R, Slice.cap 3, Slice.box 2 l,
    Slice.cup 1, Slice.cup 2, Slice.cup 1, Slice.cup 0]

/-- The sliced link diagram of the closure of the braid on three strings with the positive
crossing on its first two strings above a crossing on its last two, positive for `b = true` and
negative for `b = false`. -/
def braidClosure (b : Bool) : List (List Elementary) :=
  [[Elementary.max], [Elementary.id, Elementary.max, Elementary.id],
    [Elementary.id, Elementary.id, Elementary.max, Elementary.id, Elementary.id],
    [Elementary.crossPos, Elementary.id, Elementary.id, Elementary.id, Elementary.id],
    [Elementary.id, if b then Elementary.crossPos else Elementary.crossNeg, Elementary.id,
      Elementary.id, Elementary.id],
    [Elementary.id, Elementary.id, Elementary.min, Elementary.id, Elementary.id],
    [Elementary.id, Elementary.min, Elementary.id], [Elementary.min]]

/-- **A box turned by a quarter turn is the other crossing.**  On the last two of three strings
the box `Q` turned by a quarter turn is the positive crossing, the crossing that the upright box
`R` is on the first two strings, and the box `R` turned by a quarter turn is the negative one:
the link diagram of the closure is, up to a relabelling, the code of the closed braid with that
crossing, and it is not the code of the closed braid with the other crossing. -/
theorem linkDiagrams_quarterTurn (l : Label 2) :
    ∃ h : Valid false 0 (quarterWord l) 0, ∃ D ∈ linkDiagrams (TangleB.ofWord (quarterWord l) h),
      (Sliced.toPD (braidClosure (decide (l = Label.Q)))).Iso D ∧
        ¬ (Sliced.toPD (braidClosure (decide (l = Label.R)))).Iso D := by
  have h : Valid false 0 (quarterWord l) 0 := by
    cases l <;> decide
  refine ⟨h, _, ⟨_, h, rfl, rfl⟩, ?_, ?_⟩
  · cases l <;> decide +kernel
  · cases l <;> decide +kernel

/-- Every code of a closed network other than the empty one has a component: it is never the
code without components, the value for a list of slices that is not a closed network. -/
theorem numComponents_pos_of_mem_linkDiagrams {s : Bool} {T : TangleB Label s 0 0} (hT : T ≠ 1)
    {D : PD} (hD : D ∈ linkDiagrams T) : 0 < D.numComponentsB := by
  obtain ⟨w, h, rfl, rfl⟩ := hD
  refine numComponents_diagramOfWord_pos h ?_
  rintro rfl
  exact hT rfl

/-! ### The crossing of a box

The source builds the link diagram of a network on one 2-box by replacing the box by a crossing.
Here the two labels are replaced by the two crossings; a network on one of them has the same
crossing at every box. -/

/-- The labels of the boxes of a list of slices, from the top: `true` for `R`, `false` for
`Q`. -/
def boxLabels (w : List (Slice Label)) : List Bool :=
  w.filterMap fun g =>
    match g with
    | (_, Sum.inl _) => none
    | (_, Sum.inr ⟨_, Label.R⟩) => some true
    | (_, Sum.inr ⟨_, Label.Q⟩) => some false

theorem readSlice_flags_eq (rd : Reading) (g : Slice Label) :
    (readSlice rd g).2.2.2.1 = rd.2.2.2.1 ++ boxLabels [g] := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · simp only [readSlice]
    split
    · rw [joinEnds_flags]; simp [boxLabels]
    · simp [boxLabels]
  · simp [readSlice, boxLabels]
  · cases x <;> simp [readSlice, readBox, attach_flags, boxLabels]

theorem boxLabels_append (u v : List (Slice Label)) :
    boxLabels (u ++ v) = boxLabels u ++ boxLabels v :=
  List.filterMap_append

theorem foldl_readSlice_flags_eq (w : List (Slice Label)) (rd : Reading) :
    (w.foldl readSlice rd).2.2.2.1 = rd.2.2.2.1 ++ boxLabels w := by
  induction w generalizing rd with
  | nil => simp [boxLabels]
  | cons g w ih =>
    rw [List.foldl_cons, ih, readSlice_flags_eq, List.append_assoc, ← boxLabels_append]
    rfl

/-- At the crossing that comes from the `c`-th box of a closed network, the strand from the
lower left to the upper right end point of the box (through the darts 1 and 3) passes over
exactly when the box is labelled `R`. -/
theorem isOver_diagramOfWord {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (c : (diagramOfWord w).Crossing) :
    (boxLabels w)[(c : ℕ)]? = some ((diagramOfWord w).isOver (c, 1)) := by
  have hv : Valid false 0 w 0 ∨ Valid true 0 w 0 := by
    cases s
    · exact Or.inl h
    · exact Or.inr h
  revert c
  generalize hD : diagramOfWord w = D
  unfold diagramOfWord at hD
  rw [dif_pos hv] at hD
  subst hD
  rintro ⟨n, hn⟩
  have hn' : n < (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length := hn
  show (boxLabels w)[n]? = some (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) ==
    (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.getD n false)
  rw [foldl_readSlice_flags_eq, List.nil_append] at hn' ⊢
  rw [List.getElem?_eq_getElem hn', List.getD_eq_getElem _ _ hn']
  cases (boxLabels w)[n] <;> rfl

/-- The case of the source's networks on one 2-box: in the link diagram of a closed network
all of whose boxes are labelled `R`, every box is replaced by the same crossing, the one whose
strand from lower left to upper right passes over. -/
theorem isOver_diagramOfWord_of_forall_R {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (hR : ∀ i : ℕ, Slice.box i Label.Q ∉ w) (c : (diagramOfWord w).Crossing) :
    (diagramOfWord w).isOver (c, 1) = true := by
  have h2 : ∀ b ∈ boxLabels w, b = true := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := List.mem_filterMap.1 hb
    rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
    · cases hgb
    · cases hgb
    · cases x
      · exact (Option.some.inj hgb).symm
      · exact absurd hg (hR i)
  exact h2 _ (List.mem_of_getElem? (isOver_diagramOfWord h c))

/-- In the link diagram of a closed network all of whose boxes are labelled `Q`, every box is
replaced by the other crossing. -/
theorem isOver_diagramOfWord_of_forall_Q {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (hQ : ∀ i : ℕ, Slice.box i Label.R ∉ w) (c : (diagramOfWord w).Crossing) :
    (diagramOfWord w).isOver (c, 1) = false := by
  have h2 : ∀ b ∈ boxLabels w, b = false := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := List.mem_filterMap.1 hb
    rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
    · cases hgb
    · cases hgb
    · cases x
      · exact absurd hg (hQ i)
      · exact (Option.some.inj hgb).symm
  exact h2 _ (List.mem_of_getElem? (isOver_diagramOfWord h c))

/-- The source's networks on one 2-box: a closed network all of whose boxes are labelled `R` has
a link diagram in which every box is replaced by the same crossing, the one whose strand from
lower left to upper right passes over; if all its boxes are labelled `Q`, every box is replaced
by the other crossing. -/
theorem linkDiagrams_one_label {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    ((∀ i : ℕ, Slice.box i Label.Q ∉ w) →
        ∃ D ∈ linkDiagrams (TangleB.ofWord w h), ∀ c : D.Crossing, D.isOver (c, 1) = true) ∧
      ((∀ i : ℕ, Slice.box i Label.R ∉ w) →
        ∃ D ∈ linkDiagrams (TangleB.ofWord w h), ∀ c : D.Crossing, D.isOver (c, 1) = false) :=
  ⟨fun hR => ⟨_, ⟨w, h, rfl, rfl⟩, isOver_diagramOfWord_of_forall_R h hR⟩,
    fun hQ => ⟨_, ⟨w, h, rfl, rfl⟩, isOver_diagramOfWord_of_forall_Q h hQ⟩⟩

/-! ### The Kauffman bracket of the diagram of a network with one box -/

/-- A closed string has Kauffman bracket `δ = -A ^ 2 - A ^ (-2)`. -/
theorem kauffmanBracket_circles_one :
    LinkPoly.kauffmanBracket (circles 1) = -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
  unfold LinkPoly.kauffmanBracket
  rw [LinkPoly.bracketAt_of_numCrossings_eq_zero _ _ rfl, LinkPoly.unit_T_inv, IsUnit.unit_spec,
    IsUnit.unit_spec, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  exact pow_one _

/-- The Kauffman bracket of the link diagram of a network with one box: every code of the closure
of `R` has bracket `-A ^ 3 * δ`, the bracket of a circle with a curl of writhe `+1`, and every
code of the closure of `Q` has bracket `-A ^ (-3) * δ`, where `δ = -A ^ 2 - A ^ (-2)` is the
bracket of a closed string. -/
theorem kauffmanBracket_of_mem_linkDiagrams_closure :
    (∀ (h : Valid false 0 (closureWord Label.R) 0),
        ∀ D ∈ linkDiagrams (TangleB.ofWord (closureWord Label.R) h),
          LinkPoly.kauffmanBracket D =
            -LaurentPolynomial.T 3 * (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2))) ∧
      ∀ (h : Valid false 0 (closureWord Label.Q) 0),
        ∀ D ∈ linkDiagrams (TangleB.ofWord (closureWord Label.Q) h),
          LinkPoly.kauffmanBracket D =
            -LaurentPolynomial.T (-3) * (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) := by
  constructor
  · intro h D hD
    rw [LinkPoly.kauffmanBracket_eq_of_iso
      (iso_of_mem_linkDiagrams hD (diagramOfWord_mem_linkDiagrams _ h)),
      LinkPoly.kauffmanBracket_of_addsCurl_true closure_R_addsCurl, kauffmanBracket_circles_one]
  · intro h D hD
    rw [LinkPoly.kauffmanBracket_eq_of_iso
      (iso_of_mem_linkDiagrams hD (diagramOfWord_mem_linkDiagrams _ h)),
      LinkPoly.kauffmanBracket_of_addsCurl_false closure_Q_addsCurl, kauffmanBracket_circles_one]

end BMW

end PlanarAlgebraB
