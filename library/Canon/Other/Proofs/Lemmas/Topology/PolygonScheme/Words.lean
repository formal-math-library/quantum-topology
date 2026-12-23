import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Moves

/-!
# The words of a scheme of polygons

The words of the polygons are read cyclically: in a simple scheme each side is in one place, and a
side is followed by another when some polygon has the two in a row. For a scheme without shifts
the points of the sides are named by the side and a parameter, which does not depend on the corner
from which a polygon is read.

## Main definitions

* `Canon.PolygonScheme.IsSimple`, `Canon.PolygonScheme.IsGlued`, `Canon.PolygonScheme.Follows`;
* `Canon.PolygonScheme.IsSidePoint`, `Canon.PolygonScheme.IsFreePoint`;
* `Canon.PolygonScheme.Keeps`: an isomorphism takes the points of one side to those of another.
-/

noncomputable section

open Set

namespace Canon

section List

variable {γ : Type*} {l : List γ} {x y : γ} {u v : List γ}

/-- A word without repetitions is read from a letter in one way. -/
theorem eq_of_isRotated_cons (hd : (x :: u).Nodup) (h : x :: u ~r x :: v) : u = v := by
  obtain ⟨r, hr⟩ := h
  have hlt : r % (x :: u).length < (x :: u).length := Nat.mod_lt _ (by simp)
  have hx : (x :: u)[r % (x :: u).length] = (x :: u)[0] := by
    have h0 := List.getElem_of_eq hr (i := 0) (by simp)
    rw [List.getElem_rotate] at h0
    simpa using h0
  have := (hd.getElem_inj_iff (hi := hlt) (hj := by simp)).1 hx
  rw [← List.rotate_mod, this, List.rotate_zero] at hr
  exact (List.cons.inj hr).2

/-- A word is read from any of its letters. -/
theorem exists_isRotated_cons (h : x ∈ l) : ∃ B, l ~r x :: B := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨t ++ s, by simpa using (List.isRotated_append (l := s) (l' := x :: t))⟩

/-- A letter of a word with two letters or more has one before it. -/
theorem exists_isRotated_cons_cons (h : x ∈ l) (hl : 2 ≤ l.length) :
    ∃ r B, l ~r r :: x :: B := by
  obtain ⟨B, hB⟩ := exists_isRotated_cons h
  rcases B.eq_nil_or_concat' with rfl | ⟨B', r, rfl⟩
  · have := hB.perm.length_eq
    simp only [List.length_singleton] at this
    omega
  · exact ⟨r, B', hB.trans (List.isRotated_append (l := x :: B') (l' := [r]))⟩

/-- Two letters in a row are next to each other in a word, or are its last and its first. -/
theorem infix_or_of_isRotated (h : l ~r x :: y :: v) :
    (∃ s t, l = s ++ x :: y :: t) ∨ ∃ s, l = y :: (s ++ [x]) := by
  obtain ⟨r, hr⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at hr
  set k := r % l.length
  have hl := List.take_append_drop k l
  generalize l.take k = U at hr hl
  generalize l.drop k = W at hr hl
  subst hl
  match W, hr with
  | [], hr => exact .inl ⟨[], v, by simpa using hr⟩
  | [a], hr =>
    obtain ⟨rfl, rfl⟩ : a = x ∧ U = y :: v := by simpa using hr
    exact .inr ⟨v, by simp⟩
  | a :: b :: W, hr =>
    obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ b = y ∧ W ++ U = v := by simpa using hr
    exact .inl ⟨U, W, rfl⟩

end List

namespace PolygonScheme

variable {ι ι' α α' G : Type*} (P : PolygonScheme ι α G)

/-- Some polygon has the side. -/
def HasSide (a : α × Bool) : Prop :=
  ∃ i, a ∈ P.word i

/-- The side and the opposite one are both there. -/
def IsGlued (a : α × Bool) : Prop :=
  P.HasSide a ∧ P.HasSide (flipSide a)

/-- Each side is in one place, and a polygon has two sides at least. -/
structure IsSimple : Prop where
  nodup : ∀ i, (P.word i).Nodup
  eq_of_mem : ∀ ⦃i j a⦄, a ∈ P.word i → a ∈ P.word j → i = j
  two_le : ∀ i, 2 ≤ (P.word i).length

/-- The side `b` follows the side `a` round a polygon. -/
def Follows (a b : α × Bool) : Prop :=
  ∃ i v, P.word i ~r a :: b :: v

variable {P} {a b c : α × Bool} {i : ι} {k : ℕ}

theorem IsSide.hasSide (h : P.IsSide i k a) : P.HasSide a :=
  ⟨i, List.mem_of_getElem? h⟩

theorem HasSide.exists_isSide (h : P.HasSide a) : ∃ i k, P.IsSide i k a :=
  h.imp fun _ hi => List.mem_iff_getElem?.1 hi

theorem IsGlued.flip (h : P.IsGlued a) : P.IsGlued (flipSide a) :=
  ⟨h.2, by rw [flipSide_flipSide]; exact h.1⟩

theorem IsSimple.word_ne_nil (h : P.IsSimple) (i : ι) : P.word i ≠ [] := fun e => by
  simpa [e] using h.two_le i

theorem IsSimple.eq_of_isSide (h : P.IsSimple) {j : ι} {l : ℕ} (hk : P.IsSide i k a)
    (hl : P.IsSide j l a) : i = j ∧ k = l := by
  obtain rfl := h.eq_of_mem (List.mem_of_getElem? hk) (List.mem_of_getElem? hl)
  exact ⟨rfl, (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk).1 (h.nodup i)).1
    (hk.trans hl.symm)⟩

theorem Follows.hasSide (h : P.Follows a b) : P.HasSide a ∧ P.HasSide b := by
  obtain ⟨i, v, hv⟩ := h
  exact ⟨⟨i, hv.mem_iff.2 (by simp)⟩, ⟨i, hv.mem_iff.2 (by simp)⟩⟩

/-- A side has one side after it. -/
theorem IsSimple.follows_unique (h : P.IsSimple) (hb : P.Follows a b) (hc : P.Follows a c) :
    b = c := by
  obtain ⟨i, v, hv⟩ := hb
  obtain ⟨j, w, hw⟩ := hc
  obtain rfl := h.eq_of_mem (hv.mem_iff.2 List.mem_cons_self) (hw.mem_iff.2 List.mem_cons_self)
  exact (List.cons.inj
    (eq_of_isRotated_cons (hv.perm.nodup_iff.1 (h.nodup i)) (hv.symm.trans hw))).1

/-- A side has a side before it. -/
theorem IsSimple.exists_follows (h : P.IsSimple) (ha : P.HasSide a) : ∃ r, P.Follows r a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨r, B, hB⟩ := exists_isRotated_cons_cons hi (h.two_le i)
  exact ⟨r, i, B, hB⟩

/-- A side has one side before it. -/
theorem IsSimple.follows_unique_left (h : P.IsSimple) (ha : P.Follows a c) (hb : P.Follows b c) :
    a = b := by
  obtain ⟨i, v, hv⟩ := ha
  obtain ⟨j, w, hw⟩ := hb
  obtain rfl := h.eq_of_mem (hv.mem_iff.2 (by simp : c ∈ a :: c :: v))
    (hw.mem_iff.2 (by simp : c ∈ b :: c :: w))
  have hv' : P.word i ~r c :: (v ++ [a]) :=
    hv.trans (List.isRotated_append (l := [a]) (l' := c :: v))
  have hw' : P.word i ~r c :: (w ++ [b]) :=
    hw.trans (List.isRotated_append (l := [b]) (l' := c :: w))
  have := eq_of_isRotated_cons (hv'.perm.nodup_iff.1 (h.nodup i)) (hv'.symm.trans hw')
  simpa using congrArg List.getLast? this

/-- A side has a side after it. -/
theorem IsSimple.exists_follows_right (h : P.IsSimple) (ha : P.HasSide a) :
    ∃ b, P.Follows a b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨_ | ⟨b, v⟩, hB⟩ := exists_isRotated_cons hi
  · have h1 := hB.perm.length_eq
    have h2 := h.two_le i
    simp [h1] at h2
  · exact ⟨b, i, v, hB⟩

/-- A side is not followed by itself. -/
theorem IsSimple.follows_ne (h : P.IsSimple) (hb : P.Follows a b) : a ≠ b := by
  rintro rfl
  obtain ⟨i, v, hv⟩ := hb
  simpa using hv.perm.nodup_iff.1 (h.nodup i)

section Points

variable {P : PolygonScheme ι α PUnit.{1}} {Q : PolygonScheme ι' α' PUnit.{1}}

/-- The point `p` is on the side `a` at the parameter `s`. -/
def IsSidePoint (P : PolygonScheme ι α PUnit.{1}) (a : α × Bool) (s : ℝ) (p : P.Realisation) :
    Prop :=
  ∃ i k, P.IsSide i k a ∧ P.pt 1 i (polygonPoint (P.word i).length (k + s)) = p

/-- The point is on a side that is glued to none. -/
def IsFreePoint (P : PolygonScheme ι α PUnit.{1}) (p : P.Realisation) : Prop :=
  ∃ a s, ¬P.IsGlued a ∧ s ∈ Icc (0 : ℝ) 1 ∧ P.IsSidePoint a s p

/-- The isomorphism takes the point of `a` at each parameter to that of `b` at `u` of it. -/
def Keeps (E : Iso P Q) (a : α × Bool) (b : α' × Bool) (u : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, P.IsSidePoint a s p → Q.IsSidePoint b (u s) (E.toHomeomorph p)

theorem HasSide.exists_isSidePoint {a : α × Bool} (h : P.HasSide a) (s : ℝ) :
    ∃ p, P.IsSidePoint a s p :=
  let ⟨i, k, hk⟩ := h.exists_isSide
  ⟨_, i, k, hk, rfl⟩

theorem IsSidePoint.hasSide {a : α × Bool} {s : ℝ} {p : P.Realisation}
    (h : P.IsSidePoint a s p) : P.HasSide a :=
  let ⟨_, _, hk, _⟩ := h
  hk.hasSide

/-- In a simple scheme a side has one point at a parameter. -/
theorem IsSimple.sidePoint_unique (hP : P.IsSimple) {a : α × Bool} {s : ℝ} {p q : P.Realisation}
    (hp : P.IsSidePoint a s p) (hq : P.IsSidePoint a s q) : p = q := by
  obtain ⟨i, k, hk, rfl⟩ := hp
  obtain ⟨j, l, hl, rfl⟩ := hq
  obtain ⟨rfl, rfl⟩ := hP.eq_of_isSide hk hl
  rfl

/-- Glued sides have the same points. -/
theorem IsSidePoint.flip {a : α × Bool} {s : ℝ} {p : P.Realisation} (h : P.IsSidePoint a s p)
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : P.HasSide (flipSide a)) :
    P.IsSidePoint (flipSide a) (1 - s) p := by
  obtain ⟨i, k, hk, rfl⟩ := h
  obtain ⟨j, l, hl⟩ := ha.exists_isSide
  exact ⟨j, l, hl, (P.pt_eq_of_isSide hk hl hs 1).symm.trans (by simp)⟩

/-- A side begins where the one before it ends. -/
theorem IsSimple.sidePoint_follows (hP : P.IsSimple) {a b : α × Bool} (h : P.Follows a b)
    {p q : P.Realisation} (hp : P.IsSidePoint a 1 p) (hq : P.IsSidePoint b 0 q) : p = q := by
  obtain ⟨i, v, hv⟩ := h
  set n := (P.word i).length with hn
  obtain ⟨r, hr⟩ := hv
  have hlen : n = (a :: b :: v).length := by rw [hn, ← hr, List.length_rotate]
  have h0 := List.getElem_of_eq hr.symm (i := 0) (by simp)
  have h1 := List.getElem_of_eq hr.symm (i := 1) (by simp)
  rw [List.getElem_rotate] at h0 h1
  have hn0 : 0 < n := by rw [hlen]; simp
  have ha : P.IsSide i ((0 + r) % n) a := by
    rw [IsSide, List.getElem?_eq_getElem (Nat.mod_lt _ hn0)]; exact congrArg some h0.symm
  have hb : P.IsSide i ((1 + r) % n) b := by
    rw [IsSide, List.getElem?_eq_getElem (Nat.mod_lt _ hn0)]; exact congrArg some h1.symm
  rw [hP.sidePoint_unique hp ⟨i, _, ha, rfl⟩, hP.sidePoint_unique hq ⟨i, _, hb, rfl⟩]
  refine congrArg (P.pt 1 i) ?_
  rw [zero_add, add_zero, ← hn]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (r % n + 1) = (1 + r) % n + m * n :=
    ⟨(r % n + 1) /
      n, by rw [Nat.add_comm 1 r, Nat.add_mod r 1 n, Nat.add_mod_mod, Nat.mod_add_div']⟩
  rw [show ((r % n : ℕ) : ℝ) + 1 = ((1 + r) % n : ℕ) + m *
    n by exact_mod_cast hm, polygonPoint_add_mul]

theorem Keeps.trans {ι'' α'' : Type*} {R : PolygonScheme ι'' α'' PUnit.{1}} {E : Iso P Q}
    {E' : Iso Q R} {a : α × Bool} {b : α' × Bool} {c : α'' × Bool} {u v : ℝ → ℝ}
    (h : Keeps E a b u) (h' : Keeps E' b c v) (hu : MapsTo u (Icc 0 1) (Icc 0 1)) :
    Keeps (E.trans E') a c (v ∘ u) :=
  fun s hs p hp => h' (u s) (hu hs) _ (h s hs p hp)

/-- An isomorphism that carries every place of a side to a place of another keeps the side. -/
theorem keeps_of_carries {E : Iso P Q} {a : α × Bool} {b : α' × Bool} {u : ℝ → ℝ}
    (h : ∀ i k, P.IsSide i k a → ∃ i' k' g, Q.IsSide i' k' b ∧ E.Carries i k i' k' g u) :
    Keeps E a b u := by
  rintro s hs p ⟨i, k, hk, rfl⟩
  obtain ⟨i', k', g, hk', hc⟩ := h i k hk
  exact ⟨i', k', hk', (Subsingleton.elim g 1 ▸ hc s hs).symm⟩

/-- An isomorphism backwards: points of the one side at `u` come from points of the other. -/
theorem Keeps.symm_apply {E : Iso P Q} (hQ : Q.IsSimple) {a : α × Bool} {b : α' × Bool}
    {u : ℝ → ℝ} (h : Keeps E a b u) (ha : P.HasSide a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : Q.Realisation} (hq : Q.IsSidePoint b (u s) q) :
    P.IsSidePoint a s (E.toHomeomorph.symm q) := by
  obtain ⟨p, hp⟩ := ha.exists_isSidePoint s
  rwa [hQ.sidePoint_unique hq (h s hs p hp), Homeomorph.symm_apply_apply]

end Points

end PolygonScheme

end Canon
