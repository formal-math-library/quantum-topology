import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Basic

/-!
# The sides of the lower circles of a simple code

In a simple code the successor on the upper circles is that of the list, and each half of each
segment of an upper circle is in the word of one side of one lower circle, once.

## Main results

* `Canon.CrossingCode.IsSimple.nextUpper_apply`: the successor;
* `Canon.CrossingCode.IsSimple.nodup_flatten_sideWords`,
`Canon.CrossingCode.IsSimple.mem_sideWords`:
  the side words list every half-segment once.
-/

namespace List

variable {α : Type*} [DecidableEq α]

/-- A product of cycles fixes what is in none of their lists. -/
theorem prod_map_formPerm_apply_of_notMem {L : List (List α)} {x : α} (hx : ∀ l ∈ L, x ∉ l) :
    (L.map formPerm).prod x = x := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [map_cons, prod_cons, Equiv.Perm.mul_apply, ih fun l hl => hx l (mem_cons_of_mem _ hl),
      formPerm_apply_of_notMem (hx m mem_cons_self)]

/-- A product of disjoint cycles acts on each list as its cycle. -/
theorem prod_map_formPerm_apply {L : List (List α)} (hL : L.Pairwise List.Disjoint) {l : List α}
    (hl : l ∈ L) {x : α} (hx : x ∈ l) : (L.map formPerm).prod x = l.formPerm x := by
  induction L with
  | nil => simp at hl
  | cons m L ih =>
    rw [pairwise_cons] at hL
    rw [map_cons, prod_cons, Equiv.Perm.mul_apply]
    rcases mem_cons.1 hl with rfl | hl
    · rw [prod_map_formPerm_apply_of_notMem fun l' hl' hxl' => hL.1 l' hl' hx hxl']
    · rw [ih hL.2 hl, formPerm_apply_of_notMem]
      exact fun hm => hL.1 l hl hm (formPerm_apply_mem_of_mem hx)

end List

namespace Canon.CrossingCode

variable {g g' n : ℕ} {c : CrossingCode g g' n}

/-- The successor of a crossing is the one in the list of its upper circle. -/
theorem IsSimple.nextUpper_apply (h : c.IsSimple) {i : Fin g} {p : Fin n} (hp : p ∈ c.upper i) :
    c.nextUpper p = (c.upper i).formPerm p := by
  have : List.ofFn (fun i => (c.upper i).formPerm) = (List.ofFn c.upper).map List.formPerm := by
    rw [List.map_ofFn]; rfl
  rw [nextUpper, this]
  refine List.prod_map_formPerm_apply ?_ (List.mem_ofFn.2 ⟨i, rfl⟩) hp
  rw [List.pairwise_ofFn]
  exact fun a b hab x hxa hxb => hab.ne ((h.existsUnique_upper x).unique hxa hxb)

/-- A half-segment determines its crossing and its side. -/
theorem sideEnd_inj {left left' : Bool} {p p' : Fin n} :
    c.sideEnd left p = c.sideEnd left' p' ↔ left = left' ∧ p = p' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rcases hp : c.isPositive p <;> rcases hp' : c.isPositive p' <;> cases left <;> cases left' <;>
    simp_all [sideEnd]

/-- The half-segments on one side of a lower circle. -/
theorem mem_sideWord {j : Fin g'} {left : Bool} {a : TangleEnd (Fin n)} :
    a ∈ c.sideWord j left ↔ ∃ p ∈ c.lower j, c.sideEnd left p = a := by
  cases left <;> simp [sideWord]

/-- The side words. -/
theorem mem_sideWords_iff {w : List (TangleEnd (Fin n))} :
    w ∈ c.sideWords ↔ ∃ j left, w = c.sideWord j left := by
  simp [sideWords, Bool.exists_bool, or_comm]

/-- No half-segment occurs twice in the side words. -/
theorem IsSimple.nodup_flatten_sideWords (h : c.IsSimple) : c.sideWords.flatten.Nodup := by
  have hw : ∀ j left, (c.sideWord j left).Nodup := fun j left =>
    List.Nodup.map (fun a b hab => (sideEnd_inj.1 hab).2)
      (by cases left <;> simp [h.nodup_lower j])
  have hd : ∀ {j j' left left' a}, a ∈ c.sideWord j left → a ∈ c.sideWord j' left' →
      j = j' ∧ left = left' := by
    intro j j' left left' a ha ha'
    obtain ⟨p, hp, rfl⟩ := mem_sideWord.1 ha
    obtain ⟨p', hp', he⟩ := mem_sideWord.1 ha'
    obtain ⟨rfl, rfl⟩ := sideEnd_inj.1 he
    exact ⟨(h.existsUnique_lower p').unique hp hp', rfl⟩
  rw [List.nodup_flatten]
  refine ⟨fun w hw' => ?_, ?_⟩
  · obtain ⟨j, left, rfl⟩ := mem_sideWords_iff.1 hw'
    exact hw j left
  · rw [sideWords, List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_pair.2 fun a ha ha' => Bool.noConfusion (hd ha ha').2,
      (List.nodup_finRange g').imp fun {j j'} hne w hw w' hw' a ha ha' => hne ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> exact (hd ha ha').1

/-- Every half-segment occurs in the side words. -/
theorem IsSimple.mem_sideWords (h : c.IsSimple) (a : TangleEnd (Fin n)) :
    a ∈ c.sideWords.flatten := by
  suffices ∃ left p, c.sideEnd left p = a by
    obtain ⟨left, p, rfl⟩ := this
    obtain ⟨j, hj, -⟩ := h.existsUnique_lower p
    exact List.mem_flatten.2 ⟨_, mem_sideWords_iff.2 ⟨j, left, rfl⟩,
      mem_sideWord.2 ⟨p, hj, rfl⟩⟩
  obtain ⟨r, _ | _⟩ := a
  · exact ⟨!c.isPositive (c.nextUpper r), c.nextUpper r, by simp [sideEnd]⟩
  · exact ⟨c.isPositive r, r, by simp [sideEnd]⟩

/-- A simple code is planar once every even set of segments is the border of a colouring. -/
theorem IsSimple.isPlanar (h : c.IsSimple) (hc : ∀ E : Fin n → Bool,
      (∀ j left, StringNet.PlanarWords.parity E (c.sideWord j left) = false) →
        ∃ col : TangleEnd (Fin n) → Bool, (∀ a, col a.flip = xor (col a) (E a.1)) ∧
          ∀ j left, ∃ x, StringNet.PlanarWords.Follows E col x (c.sideWord j left) x) :
    c.IsPlanar where
  nodup := h.nodup_flatten_sideWords
  flip_mem _ _ := h.mem_sideWords _
  exists_colour E hE := by
    obtain ⟨col, h1, h2⟩ := hc E fun j left => hE _ (mem_sideWords_iff.2 ⟨j, left, rfl⟩)
    exact ⟨col, fun a _ => h1 a, fun w hw => by
      obtain ⟨j, left, rfl⟩ := mem_sideWords_iff.1 hw
      exact h2 j left⟩

end Canon.CrossingCode
