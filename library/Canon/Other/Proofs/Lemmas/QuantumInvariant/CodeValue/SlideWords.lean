import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Simple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Cylinder.FlatteningMap

/-!
# The sides of a slide

When a lower circle is slid over the left side of another in its direction, starting at the end of
its list, each upper segment survives as its part beyond the copy, and short segments appear
between the other circle and the copy. The sides of the new code are those of the old one with
these names, except that the left of the slid circle is extended by the left of the other, and the
short segments run between the left of the other and the right of the slid one.

## Main definitions

* `Canon.CrossingCode.SlideData`: such a slide;
* `Canon.CrossingCode.SlideData.long`, `Canon.CrossingCode.SlideData.innerWord`: the segments of
  the new code.

## Main results

* `Canon.CrossingCode.SlideData.sideWord_slid_false`,
  `Canon.CrossingCode.SlideData.sideWord_slid_true`,
  `Canon.CrossingCode.SlideData.sideWord_over_true`:
  the sides that change.
-/

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- In a list whose entries are replaced by nonempty lists, the last entry of a replacement is
followed by the first of the next. -/
theorem formPerm_flatMap {l : List α} {f : α → List β} (hl : l.Nodup) (hn : (l.flatMap f).Nodup)
    {x : α} (hx : x ∈ l) {A : List β} {a : β} (ha : f x = A ++ [a]) {b : β} {B : List β}
    (hb : f (l.formPerm x) = b :: B) : (l.flatMap f).formPerm a = b := by
  obtain ⟨u, v, rfl⟩ := append_of_mem hx
  have hr : u ++ x :: v ~r x :: (v ++ u) := isRotated_append (l := u) (l' := x :: v)
  rw [formPerm_eq_of_isRotated hl hr] at hb
  have hf : (u ++ x :: v).flatMap f ~r a :: ((v ++ u).flatMap f ++ A) := by
    rw [flatMap_append, flatMap_cons, ha, flatMap_append]
    simpa using isRotated_append (l := u.flatMap f ++ A) (l' := [a] ++ v.flatMap f)
  have hn' := hf.perm.nodup_iff.1 hn
  rw [formPerm_eq_of_isRotated hn hf]
  have hxr := hr.perm.nodup_iff.1 hl
  generalize v ++ u = r at hb hn' hxr ⊢
  cases r with
  | nil =>
    rw [formPerm_singleton, Equiv.Perm.one_apply, ha] at hb
    cases A with
    | nil => simp_all
    | cons a₀ A =>
      obtain ⟨rfl, -⟩ := List.cons.inj hb
      simpa using formPerm_apply_head a a₀ A (by simpa using hn')
  | cons y r =>
    rw [formPerm_apply_head x y r hxr] at hb
    rw [flatMap_cons, hb, cons_append, cons_append] at hn' ⊢
    exact formPerm_apply_head a b _ hn'

end List

namespace Canon.CrossingCode

open List

variable {g g' n n₁ : ℕ}

/-- A slide over the left side of a lower circle in its direction, at the end of the list of the
slid circle. -/
structure SlideData (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁) where
  /-- The slid circle. -/
  slid : Fin g'
  /-- The circle slid over. -/
  over : Fin g'
  /-- The crossings that stay. -/
  old : Fin n → Fin n₁
  /-- The new crossings beside those of the circle slid over. -/
  mate : Fin n → Fin n₁
  slid_ne_over : slid ≠ over
  bijective : Function.Bijective (Sum.elim old fun p : {p // p ∈ c.lower over} => mate p)
  upper_eq : ∀ i, c₁.upper i =
    (c.upper i).flatMap (withCopy old mate c.isPositive (c.lower over) true)
  lower_slid : c₁.lower slid = (c.lower slid).map old ++ (c.lower over).map mate
  lower_of_ne : ∀ i, i ≠ slid → c₁.lower i = (c.lower i).map old
  isPositive_old : ∀ p, c₁.isPositive (old p) = c.isPositive p
  isPositive_mate : ∀ p ∈ c.lower over, c₁.isPositive (mate p) = c.isPositive p

namespace SlideData

variable {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} (d : SlideData c c₁)

/-- Such a slide is a slide. -/
theorem isSlide (d : SlideData c c₁) : c.IsSlide c₁ :=
  ⟨d.slid, d.over, true, false, d.old, d.mate, c.lower d.slid, [], d.slid_ne_over, d.bijective,
    (List.append_nil _).symm, d.upper_eq, by simpa using d.lower_slid, d.lower_of_ne,
    d.isPositive_old, fun p hp => by simpa using d.isPositive_mate p hp⟩

theorem old_injective : Function.Injective d.old :=
  fun _ _ h => Sum.inl_injective (d.bijective.1 h)

theorem old_ne_mate (p : Fin n) {q : Fin n} (hq : q ∈ c.lower d.over) : d.old p ≠ d.mate q :=
  fun e => Sum.inl_ne_inr (d.bijective.1 (a₁ := .inl p) (a₂ := .inr ⟨q, hq⟩) e)

theorem mate_injOn {p q : Fin n} (hp : p ∈ c.lower d.over) (hq : q ∈ c.lower d.over)
    (h : d.mate p = d.mate q) : p = q :=
  congrArg Subtype.val (Sum.inr_injective (d.bijective.1 (a₁ := .inr ⟨p, hp⟩)
    (a₂ := .inr ⟨q, hq⟩) h))

/-- The crossings of the new code. -/
theorem cases (x : Fin n₁) : (∃ p, d.old p = x) ∨ ∃ p ∈ c.lower d.over, d.mate p = x := by
  obtain ⟨p | ⟨p, hp⟩, rfl⟩ := d.bijective.2 x
  exacts [.inl ⟨p, rfl⟩, .inr ⟨p, hp, rfl⟩]

/-- The crossing where the part of a segment beyond the copy starts. -/
def long (p : Fin n) : Fin n₁ :=
  if p ∈ c.lower d.over ∧ c.isPositive p = true then d.mate p else d.old p

/-- The first of the crossings that replace a crossing on its upper circle. -/
def first (p : Fin n) : Fin n₁ :=
  if p ∈ c.lower d.over ∧ c.isPositive p = false then d.mate p else d.old p

/-- The end on the left of the circle slid over of the short segment at a crossing. -/
def shortEnd (p : Fin n) : TangleEnd (Fin n₁) :=
  (bif c.isPositive p then d.old p else d.mate p, c.isPositive p)

/-- An end named in the new code. -/
def longEnd (a : TangleEnd (Fin n)) : TangleEnd (Fin n₁) :=
  (d.long a.1, a.2)

/-- The short segments, as seen from the left of the circle slid over. -/
def innerWord : List (TangleEnd (Fin n₁)) :=
  (c.lower d.over).reverse.map d.shortEnd

/-- The part beyond the copy determines the segment. -/
theorem long_injective : Function.Injective d.long := by
  intro p q h
  simp only [long] at h
  split_ifs at h with hp hq hq
  exacts [d.mate_injOn hp.1 hq.1 h, absurd h.symm (d.old_ne_mate q hp.1),
    absurd h (d.old_ne_mate p hq.1), d.old_injective h]

/-- The parts beyond the copy keep their circles. -/
theorem long_mem_upper (p : Fin n) {i : Fin g} (hp : p ∈ c.upper i) :
    d.long p ∈ c₁.upper i := by
  rw [d.upper_eq, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  by_cases h : p ∈ c.lower d.over <;> cases hs : c.isPositive p <;> simp [withCopy, long, h, hs]

/-- The part beyond the copy leads to what replaces the next crossing. -/
theorem nextUpper_long (h : c.IsSimple) (p : Fin n) :
    c₁.nextUpper (d.long p) = d.first (c.nextUpper p) := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  have hs := d.isSlide.isSimple h
  rw [hs.nextUpper_apply (d.long_mem_upper p hi), h.nextUpper_apply hi, d.upper_eq]
  refine List.formPerm_flatMap (h.nodup_upper i) (d.upper_eq i ▸ hs.nodup_upper i) hi
    (A := if p ∈ c.lower d.over then [bif c.isPositive p then d.old p else d.mate p] else [])
    ?_ (B := if (c.upper i).formPerm p ∈ c.lower d.over then
      [bif c.isPositive ((c.upper i).formPerm p) then d.mate ((c.upper i).formPerm p)
        else d.old ((c.upper i).formPerm p)] else []) ?_
  · by_cases hp : p ∈ c.lower d.over <;> cases hs' : c.isPositive p <;>
      simp [withCopy, long, hp, hs']
  · generalize (c.upper i).formPerm p = q
    by_cases hq : q ∈ c.lower d.over <;> cases hs' : c.isPositive q <;>
      simp [withCopy, first, hq, hs']

/-- A short segment leads to the part beyond the copy. -/
theorem nextUpper_shortEnd (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.lower d.over) :
    c₁.nextUpper (d.shortEnd p).1 = d.long p := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  have hs := d.isSlide.isSimple h
  obtain ⟨u, v, huv⟩ := List.append_of_mem hi
  let w := withCopy d.old d.mate c.isPositive (c.lower d.over) true
  have hw : w p = [(d.shortEnd p).1, d.long p] := by
    cases hs' : c.isPositive p <;> simp [w, withCopy, shortEnd, long, hp, hs']
  have hr : c₁.upper i ~r (d.shortEnd p).1 :: d.long p :: (v.flatMap w ++ u.flatMap w) := by
    rw [d.upper_eq, huv, List.flatMap_append, List.flatMap_cons]
    change u.flatMap w ++ (w p ++ v.flatMap w) ~r _
    rw [hw]
    simpa using List.isRotated_append (l := u.flatMap w)
      (l' := [(d.shortEnd p).1, d.long p] ++ v.flatMap w)
  rw [hs.nextUpper_apply (hr.mem_iff.2 List.mem_cons_self),
    List.formPerm_eq_of_isRotated (hs.nodup_upper i) hr]
  exact List.formPerm_apply_head _ _ _ (hr.perm.nodup_iff.1 (hs.nodup_upper i))

/-- Off the left of the circle slid over the ends of a crossing that stays are renamed. -/
theorem sideEnd_old (h : c.IsSimple) {left : Bool} {p : Fin n}
    (hp : left = true → p ∉ c.lower d.over) :
    c₁.sideEnd left (d.old p) = d.longEnd (c.sideEnd left p) := by
  simp only [sideEnd, d.isPositive_old, longEnd]
  cases hl : left == c.isPositive p
  · simp only [cond_false, Prod.mk.injEq, and_true]
    rw [Equiv.symm_apply_eq, d.nextUpper_long h, Equiv.apply_symm_apply, first, if_neg]
    rintro ⟨hpj, hs⟩
    cases left <;> simp_all
  · simp only [cond_true, Prod.mk.injEq, and_true]
    rw [long, if_neg]
    rintro ⟨hpj, hs⟩
    cases left <;> simp_all

/-- The copy carries the ends on the left of the circle slid over. -/
theorem sideEnd_true_mate (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.lower d.over) :
    c₁.sideEnd true (d.mate p) = d.longEnd (c.sideEnd true p) := by
  simp only [sideEnd, d.isPositive_mate p hp, longEnd]
  cases hs : c.isPositive p
  · simp only [show (true == false) = false from rfl, cond_false, Prod.mk.injEq, and_true]
    rw [Equiv.symm_apply_eq, d.nextUpper_long h, Equiv.apply_symm_apply, first, if_pos ⟨hp, hs⟩]
  · simp [long, hp, hs]

/-- The circle slid over keeps only short segments on its left. -/
theorem sideEnd_true_old (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.lower d.over) :
    c₁.sideEnd true (d.old p) = d.shortEnd p := by
  cases hs : c.isPositive p
  · simp only [sideEnd, d.isPositive_old, hs, show (true == false) = false from rfl, cond_false,
      shortEnd, Prod.mk.injEq, and_true]
    rw [Equiv.symm_apply_eq]
    have := d.nextUpper_shortEnd h hp
    simp only [shortEnd, hs, cond_false, long, Bool.false_eq_true, and_false, if_false] at this
    exact this.symm
  · simp [sideEnd, d.isPositive_old, hs, shortEnd]

/-- The short segments end on the right of the copy. -/
theorem sideEnd_false_mate (h : c.IsSimple) {p : Fin n} (hp : p ∈ c.lower d.over) :
    c₁.sideEnd false (d.mate p) = (d.shortEnd p).flip := by
  cases hs : c.isPositive p
  · simp [sideEnd, d.isPositive_mate p hp, hs, shortEnd, TangleEnd.flip]
  · simp only [sideEnd, d.isPositive_mate p hp, hs, Bool.false_beq, Bool.not_true, cond_false,
      shortEnd, TangleEnd.flip, Prod.mk.injEq, and_true]
    rw [Equiv.symm_apply_eq]
    have := d.nextUpper_shortEnd h hp
    simp only [shortEnd, hs, cond_true, long, hp, and_self, if_true] at this
    exact this.symm

/-- The circles that do not take part keep their sides. -/
theorem sideWord_of_ne (h : c.IsSimple) {i : Fin g'} (hi : i ≠ d.slid) (left : Bool)
    (hio : left = true → i ≠ d.over) :
    c₁.sideWord i left = (c.sideWord i left).map d.longEnd := by
  rw [sideWord, sideWord, d.lower_of_ne i hi]
  cases left
  · simp only [cond_false, List.map_map]
    exact List.map_congr_left fun p _ => d.sideEnd_old h (by simp)
  · simp only [cond_true, ← List.map_reverse, List.map_map]
    refine List.map_congr_left fun p hp => d.sideEnd_old h fun _ hpo => hio rfl ?_
    exact (h.existsUnique_lower p).unique (List.mem_reverse.1 hp) hpo

/-- The left of the circle slid over. -/
theorem sideWord_over_true (h : c.IsSimple) : c₁.sideWord d.over true = d.innerWord := by
  rw [sideWord, d.lower_of_ne _ d.slid_ne_over.symm, cond_true, ← List.map_reverse, List.map_map,
    innerWord]
  exact List.map_congr_left fun p hp => d.sideEnd_true_old h (List.mem_reverse.1 hp)

/-- The left of the slid circle. -/
theorem sideWord_slid_true (h : c.IsSimple) : c₁.sideWord d.slid true =
    (c.sideWord d.over true).map d.longEnd ++ (c.sideWord d.slid true).map d.longEnd := by
  simp only [sideWord, d.lower_slid, cond_true, List.reverse_append, List.map_append,
    ← List.map_reverse, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun p hp => ?_)
    (List.map_congr_left fun p hp => ?_)
  · exact d.sideEnd_true_mate h (List.mem_reverse.1 hp)
  · refine d.sideEnd_old h fun _ hpo => d.slid_ne_over ?_
    exact (h.existsUnique_lower p).unique (List.mem_reverse.1 hp) hpo

/-- The right of the slid circle. -/
theorem sideWord_slid_false (h : c.IsSimple) : c₁.sideWord d.slid false =
    (c.sideWord d.slid false).map d.longEnd ++ TuraevViro.reverseEnds d.innerWord := by
  rw [TuraevViro.reverseEnds_eq, innerWord]
  simp only [sideWord, d.lower_slid, cond_false, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun p _ => d.sideEnd_old h (by simp)) ?_
  rw [← List.map_reverse, List.reverse_reverse]
  exact List.map_congr_left fun p hp => d.sideEnd_false_mate h hp

end SlideData

end Canon.CrossingCode
