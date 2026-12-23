import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side

/-!
# Removing a bigon keeps a code planar

A bigon inserts two neighbours on an upper and on a lower circle. On each side of the lower circle
they are the ends of one segment or of two segments that merge when the bigon is removed, so an
even set of segments of the smaller code extends to one of the larger, and a colouring restricts.

## Main results

* `Canon.CrossingCode.IsBigon.isSimple`: the larger code is simple;
* `Canon.CrossingCode.IsBigon.isPlanar`, `Canon.CrossingCode.IsBigon.isPlanarPair`: removal keeps
  planarity.
-/

namespace Canon.CrossingCode

open StringNet.PlanarWords

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

/-- The data of a bigon. -/
structure BigonData (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁) where
  /-- The crossings that stay. -/
  old : Fin n → Fin n₁
  /-- The new crossing met first along the upper circle. -/
  fst : Fin n₁
  /-- The new crossing met second along the upper circle. -/
  snd : Fin n₁
  /-- The upper circle. -/
  up : Fin g
  /-- The lower circle. -/
  low : Fin g'
  /-- The upper circle before the bigon. -/
  upBefore : List (Fin n)
  /-- The upper circle after the bigon. -/
  upAfter : List (Fin n)
  /-- The lower circle before the bigon. -/
  lowBefore : List (Fin n)
  /-- The lower circle after the bigon. -/
  lowAfter : List (Fin n)
  bijective : Function.Bijective (Sum.elim old ![fst, snd])
  upper_eq : c.upper up = upBefore ++ upAfter
  lower_eq : c.lower low = lowBefore ++ lowAfter
  upper₁_eq : c₁.upper up = upBefore.map old ++ ([fst, snd] ++ upAfter.map old)
  lower₁_eq : c₁.lower low = lowBefore.map old ++ ([fst, snd] ++ lowAfter.map old) ∨
    c₁.lower low = lowBefore.map old ++ ([snd, fst] ++ lowAfter.map old)
  upper_of_ne : ∀ a, a ≠ up → c₁.upper a = (c.upper a).map old
  lower_of_ne : ∀ a, a ≠ low → c₁.lower a = (c.lower a).map old
  isPositive_old : ∀ r, c₁.isPositive (old r) = c.isPositive r
  isPositive_snd : c₁.isPositive snd = !c₁.isPositive fst

theorem IsBigon.nonempty_data (h : c.IsBigon c₁) : Nonempty (BigonData c c₁) := by
  obtain ⟨old, p, q, i, j, u, v, u', v', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨old, p, q, i, j, u, v, u', v', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

namespace BigonData

theorem old_injective (d : BigonData c c₁) : Function.Injective d.old :=
  fun _ _ h => Sum.inl_injective (d.bijective.1 h)

theorem old_ne_fst (d : BigonData c c₁) (r : Fin n) : d.old r ≠ d.fst := fun h => by
  simpa using @d.bijective.1 (Sum.inl r) (Sum.inr 0) h

theorem old_ne_snd (d : BigonData c c₁) (r : Fin n) : d.old r ≠ d.snd := fun h => by
  simpa using @d.bijective.1 (Sum.inl r) (Sum.inr 1) h

theorem fst_ne_snd (d : BigonData c c₁) : d.fst ≠ d.snd := fun h => by
  simpa using @d.bijective.1 (Sum.inr 0) (Sum.inr 1) h

/-- The crossings of the larger code. -/
theorem cases (d : BigonData c c₁) (x : Fin n₁) :
    (∃ r, d.old r = x) ∨ x = d.fst ∨ x = d.snd := by
  obtain ⟨r | t, rfl⟩ := d.bijective.2 x
  · exact Or.inl ⟨r, rfl⟩
  · fin_cases t <;> simp

/-- Nothing repeats and each crossing lies on one circle when two new crossings are inserted side
by side in a family of lists that has both properties. -/
theorem insertion (d : BigonData c c₁) {m : ℕ} {L : Fin m → List (Fin n)}
    {L₁ : Fin m → List (Fin n₁)} {i : Fin m} {u v : List (Fin n)}
    (hL : L i = u ++ v) (hnd : ∀ a, (L a).Nodup) (hex : ∀ r, ∃! a, r ∈ L a)
    (hi : L₁ i = u.map d.old ++ ([d.fst, d.snd] ++ v.map d.old) ∨
      L₁ i = u.map d.old ++ ([d.snd, d.fst] ++ v.map d.old))
    (hne : ∀ a, a ≠ i → L₁ a = (L a).map d.old) :
    (∀ a, (L₁ a).Nodup) ∧ ∀ x, ∃! a, x ∈ L₁ a := by
  have hp : (L₁ i).Perm (d.fst :: d.snd :: (L i).map d.old) := by
    rw [List.perm_iff_count]
    intro x
    rcases hi with h | h <;> simp [h, hL, List.count_cons] <;> omega
  have hmem : ∀ a x, x ∈ L₁ a ↔
      (∃ r ∈ L a, d.old r = x) ∨ a = i ∧ (x = d.fst ∨ x = d.snd) := fun a x => by
    rcases eq_or_ne a i with rfl | ha
    · rw [hp.mem_iff]; simp only [List.mem_cons, List.mem_map, true_and]; exact or_rotate.symm
    · rw [hne a ha, List.mem_map]; simp [ha]
  refine ⟨fun a => ?_, fun x => ?_⟩
  · rcases eq_or_ne a i with rfl | ha
    · rw [hp.nodup_iff, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, (hnd a).map d.old_injective⟩
      · simpa [d.fst_ne_snd] using fun r _ => d.old_ne_fst r
      · simpa using fun r _ => d.old_ne_snd r
    · rw [hne a ha]; exact (hnd a).map d.old_injective
  · rcases d.cases x with ⟨r, rfl⟩ | hx
    · obtain ⟨a, ha, huniq⟩ := hex r
      refine ⟨a, (hmem a _).2 (Or.inl ⟨r, ha, rfl⟩), fun b hb => huniq b ?_⟩
      rcases (hmem b _).1 hb with ⟨r', hr', he⟩ | ⟨-, he | he⟩
      · exact d.old_injective he ▸ hr'
      · exact absurd he (d.old_ne_fst r)
      · exact absurd he (d.old_ne_snd r)
    · refine ⟨i, (hmem i x).2 (Or.inr ⟨rfl, hx⟩), fun b hb => ?_⟩
      rcases (hmem b x).1 hb with ⟨r, -, rfl⟩ | ⟨hb, -⟩
      · rcases hx with hx | hx
        exacts [absurd hx (d.old_ne_fst r), absurd hx (d.old_ne_snd r)]
      · exact hb

/-- The larger code of a bigon is simple. -/
theorem isSimple (d : BigonData c c₁) (h : c.IsSimple) : c₁.IsSimple :=
  have hu := d.insertion d.upper_eq h.nodup_upper h.existsUnique_upper (Or.inl d.upper₁_eq)
    d.upper_of_ne
  have hl := d.insertion d.lower_eq h.nodup_lower h.existsUnique_lower d.lower₁_eq d.lower_of_ne
  ⟨hu.1, hl.1, hu.2, hl.2⟩

/-- The segment between the new crossings. -/
theorem nextUpper_fst (d : BigonData c c₁) (h : c.IsSimple) : c₁.nextUpper d.fst = d.snd := by
  have hs := d.isSimple h
  rw [hs.nextUpper_apply (i := d.up) (by simp [d.upper₁_eq]),
    List.formPerm_eq_of_isRotated (hs.nodup_upper _) (show c₁.upper d.up ~r
      [d.fst, d.snd] ++ d.upAfter.map d.old ++ d.upBefore.map d.old by
      rw [d.upper₁_eq]; exact List.isRotated_append)]
  exact List.formPerm_apply_head _ _ _
    (List.isRotated_append.perm.nodup_iff.1 (d.upper₁_eq ▸ hs.nodup_upper d.up))

/-- A crossing that stays has its old successor, unless the bigon lies in that segment: then the
first new crossing follows it and the old successor follows the second. -/
theorem nextUpper_old (d : BigonData c c₁) (h : c.IsSimple) (r : Fin n) :
    c₁.nextUpper (d.old r) = d.old (c.nextUpper r) ∨
      c₁.nextUpper (d.old r) = d.fst ∧ c₁.nextUpper d.snd = d.old (c.nextUpper r) := by
  have hs := d.isSimple h
  obtain ⟨a, ha, -⟩ := h.existsUnique_upper r
  rcases eq_or_ne a d.up with rfl | hne
  · set w := d.upAfter ++ d.upBefore
    have hw : c.upper d.up ~r w := by rw [d.upper_eq]; exact List.isRotated_append
    have hw₁ : c₁.upper d.up ~r d.fst :: d.snd :: w.map d.old := by
      rw [d.upper₁_eq]
      simpa [w] using List.isRotated_append (l := d.upBefore.map d.old)
        (l' := [d.fst, d.snd] ++ d.upAfter.map d.old)
    have hn : w.Nodup := hw.perm.nodup_iff.1 (h.nodup_upper _)
    have hn₁ := hw₁.perm.nodup_iff.1 (hs.nodup_upper _)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hw.mem_iff.1 ha)
    have hmem : d.old w[k] ∈ c₁.upper d.up := hw₁.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hk))))
    rw [h.nextUpper_apply ha, List.formPerm_eq_of_isRotated (h.nodup_upper _) hw,
      hs.nextUpper_apply hmem, hs.nextUpper_apply (i := d.up) (p := d.snd) (by simp [d.upper₁_eq]),
      List.formPerm_eq_of_isRotated (hs.nodup_upper _) hw₁,
      List.formPerm_apply_getElem w hn k hk]
    have e1 : d.old w[k] = (d.fst :: d.snd :: w.map d.old)[k + 2]'(by simp; omega) := by simp
    have e2 : d.snd = (d.fst :: d.snd :: w.map d.old)[1]'(by simp) := rfl
    rcases Nat.lt_or_ge (k + 1) w.length with hlt | hge
    · left
      rw [e1, List.formPerm_apply_getElem _ hn₁ _ _]
      simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show k + 2 + 1 < w.length + 1 + 1 by omega)]
    · have hk1 : k + 1 = w.length := by omega
      right
      rw [e1]
      conv => enter [2, 1, 2]; rw [e2]
      rw [List.formPerm_apply_getElem _ hn₁ _ _, List.formPerm_apply_getElem _ hn₁ _ _]
      simp [hk1, Nat.mod_eq_of_lt (show 1 + 1 < w.length + 1 + 1 by omega),
        show k + 2 + 1 = w.length + 1 + 1 by omega]
  · left
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem ha
    have hn₁ : ((c.upper a).map d.old).Nodup := (h.nodup_upper a).map d.old_injective
    rw [hs.nextUpper_apply (i := a) (by rw [d.upper_of_ne a hne]; simpa [d.old_injective] using ha),
      h.nextUpper_apply ha, d.upper_of_ne a hne, ← hkr,
      List.formPerm_apply_getElem _ (h.nodup_upper a) k hk]
    have e : d.old (c.upper a)[k] = ((c.upper a).map d.old)[k]'(by simpa using hk) := by simp
    rw [e, List.formPerm_apply_getElem _ hn₁ _ _]
    simp

/-- The ends of the segments of the smaller code among those of the larger. -/
def endMap (d : BigonData c c₁) : TangleEnd (Fin n) → TangleEnd (Fin n₁)
  | (r, true) => (d.old r, true)
  | (r, false) => (c₁.nextUpper.symm (d.old (c.nextUpper r)), false)

theorem sideEnd_old (d : BigonData c c₁) (left : Bool) (r : Fin n) :
    c₁.sideEnd left (d.old r) = d.endMap (c.sideEnd left r) := by
  rcases hl : (left == c.isPositive r) with _ | _ <;>
    simp [sideEnd, d.isPositive_old, hl, endMap]

/-- The side words differ by the two ends at the bigon. -/
theorem exists_sideWord_eq (d : BigonData c c₁) (left : Bool) :
    ∃ A B a b, c.sideWord d.low left = A ++ B ∧
      c₁.sideWord d.low left = A.map d.endMap ++ ([a, b] ++ B.map d.endMap) ∧
      (a = c₁.sideEnd left d.fst ∧ b = c₁.sideEnd left d.snd ∨
        a = c₁.sideEnd left d.snd ∧ b = c₁.sideEnd left d.fst) := by
  have hold : ∀ (l : List (Fin n)), (l.map d.old).map (c₁.sideEnd left) =
      (l.map (c.sideEnd left)).map d.endMap := fun l => by
    simp [List.map_map, Function.comp_def, d.sideEnd_old]
  cases left
  · rcases d.lower₁_eq with h | h
    · exact ⟨d.lowBefore.map (c.sideEnd false), d.lowAfter.map (c.sideEnd false), _, _,
        by simp [sideWord, d.lower_eq], by simp [sideWord, h, ← hold], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨d.lowBefore.map (c.sideEnd false), d.lowAfter.map (c.sideEnd false), _, _,
        by simp [sideWord, d.lower_eq], by simp [sideWord, h, ← hold], Or.inr ⟨rfl, rfl⟩⟩
  · rcases d.lower₁_eq with h | h
    · exact ⟨d.lowAfter.reverse.map (c.sideEnd true), d.lowBefore.reverse.map
          (c.sideEnd true), _, _,
        by simp [sideWord, d.lower_eq], by simp [sideWord, h, ← hold], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨d.lowAfter.reverse.map (c.sideEnd true), d.lowBefore.reverse.map
          (c.sideEnd true), _, _,
        by simp [sideWord, d.lower_eq], by simp [sideWord, h, ← hold], Or.inl ⟨rfl, rfl⟩⟩

/-- The side words off the bigon. -/
theorem sideWord_of_ne (d : BigonData c c₁) {a : Fin g'} (ha : a ≠ d.low) (left : Bool) :
    c₁.sideWord a left = (c.sideWord a left).map d.endMap := by
  cases left <;> simp [sideWord, d.lower_of_ne a ha, List.map_map, Function.comp_def, d.sideEnd_old]

/-- An even set of segments of the smaller code, extended to the larger. -/
noncomputable def extendEdges (d : BigonData c c₁) (E : Fin n → Bool) : Fin n₁ → Bool :=
  Function.update (Function.extend d.old E fun _ => false) d.snd
    (Function.extend d.old E (fun _ => false) (c₁.nextUpper.symm d.fst))

theorem extendEdges_old (d : BigonData c c₁) (E : Fin n → Bool) (r : Fin n) :
    d.extendEdges E (d.old r) = E r := by
  rw [extendEdges, Function.update_of_ne (d.old_ne_snd r), d.old_injective.extend_apply]

theorem extendEdges_endMap (d : BigonData c c₁) (h : c.IsSimple) (E : Fin n → Bool) :
    ∀ a : TangleEnd (Fin n), d.extendEdges E (d.endMap a).1 = E a.1
  | (r, true) => d.extendEdges_old E r
  | (r, false) => by
    show d.extendEdges E (c₁.nextUpper.symm (d.old (c.nextUpper r))) = E r
    rcases d.nextUpper_old h r with e | ⟨e, e'⟩
    · rw [← e, Equiv.symm_apply_apply, d.extendEdges_old]
    · rw [← e', Equiv.symm_apply_apply, extendEdges, Function.update_self, ← e,
        Equiv.symm_apply_apply, d.old_injective.extend_apply]

/-- The two ends at the bigon are chosen together. -/
theorem extendEdges_sideEnd (d : BigonData c c₁) (h : c.IsSimple) (E : Fin n → Bool)
    (left : Bool) : d.extendEdges E (c₁.sideEnd left d.fst).1 =
      d.extendEdges E (c₁.sideEnd left d.snd).1 := by
  have hp : c₁.nextUpper.symm d.snd = d.fst := by rw [← d.nextUpper_fst h, Equiv.symm_apply_apply]
  rcases hl : (left == c₁.isPositive d.fst) with _ | _
  · have hl' : (left == c₁.isPositive d.snd) = true := by
      rw [d.isPositive_snd]; revert hl; cases left <;> cases c₁.isPositive d.fst <;> simp
    simp only [sideEnd, hl, hl', cond_true, cond_false]
    rcases eq_or_ne (c₁.nextUpper.symm d.fst) d.snd with e | e
    · rw [e]
    · simp [extendEdges, Function.update_of_ne e]
  · have hl' : (left == c₁.isPositive d.snd) = false := by
      rw [d.isPositive_snd]; revert hl; cases left <;> cases c₁.isPositive d.fst <;> simp
    simp only [sideEnd, hl, hl', cond_true, cond_false, hp]

/-- Removing a bigon keeps the surface cut along the lower circles planar. -/
theorem isPlanar (d : BigonData c c₁) (h : c.IsSimple) (h₁ : c₁.IsPlanar) : c.IsPlanar := by
  have hs := d.isSimple h
  refine h.isPlanar fun E hE => ?_
  set E₁ := d.extendEdges E with hE₁
  have hE₁' : ∀ a, E₁ (d.endMap a).1 = E a.1 := d.extendEdges_endMap h E
  have hpar : ∀ w : List (TangleEnd (Fin n)), parity E₁ (w.map d.endMap) = parity E w := fun w => by
    simp [parity, List.map_map, Function.comp_def, hE₁']
  have hends : ∀ left, ∃ A B a b, c.sideWord d.low left = A ++ B ∧
      c₁.sideWord d.low left = A.map d.endMap ++ ([a, b] ++ B.map d.endMap) ∧
      E₁ a.1 = E₁ b.1 ∧ (a = c₁.sideEnd left d.fst ∧ b = c₁.sideEnd left d.snd ∨
        a = c₁.sideEnd left d.snd ∧ b = c₁.sideEnd left d.fst) := fun left => by
    obtain ⟨A, B, a, b, e, e₁, hab⟩ := d.exists_sideWord_eq left
    refine ⟨A, B, a, b, e, e₁, ?_, hab⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact d.extendEdges_sideEnd h E left
    · exact (d.extendEdges_sideEnd h E left).symm
  obtain ⟨col, hflip, hfol⟩ := h₁.exists_colour E₁ fun w hw => by
    obtain ⟨j, left, rfl⟩ := mem_sideWords_iff.1 hw
    rcases eq_or_ne j d.low with rfl | hj
    · obtain ⟨A, B, a, b, e, e₁, hab, -⟩ := hends left
      rw [e₁, parity_append, parity_append, hpar, hpar]
      have := hE d.low left
      rw [e, parity_append] at this
      simpa [parity, hab] using this
    · rw [d.sideWord_of_ne hj, hpar, hE]
  have hflip' : ∀ a, col a.flip = xor (col a) (E₁ a.1) := fun a => hflip a (hs.mem_sideWords a)
  have hfol' : ∀ left, ∃ A B a b, c.sideWord d.low left = A ++ B ∧
      (a = c₁.sideEnd left d.fst ∧ b = c₁.sideEnd left d.snd ∨
        a = c₁.sideEnd left d.snd ∧ b = c₁.sideEnd left d.fst) ∧
      col b = xor (col a) (E₁ b.1) ∧
      ∃ x, Follows E₁ col x (A.map d.endMap ++ B.map d.endMap) x := fun left => by
    obtain ⟨A, B, a, b, e, e₁, hab, hab'⟩ := hends left
    obtain ⟨x, hx⟩ := hfol _ (mem_sideWords_iff.2 ⟨d.low, left, rfl⟩)
    rw [e₁, follows_append] at hx
    obtain ⟨y, hA, ha, hb, hB⟩ := hx
    refine ⟨A, B, a, b, e, hab', hb, x, (follows_append _ _ _ _).2 ⟨y, hA, ?_⟩⟩
    have : col b = y := by rw [hb, ha, hab, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    exact this ▸ hB
  have hmap : ∀ (x : Bool) (w : List (TangleEnd (Fin n))) (y : Bool),
      Follows E₁ col x (w.map d.endMap) y ↔ Follows E (col ∘ d.endMap) x w y := by
    intro x w y
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => simp [Follows, ih, hE₁']
  have hkey : ∀ r : Fin n,
      col (d.endMap (r, false)) = xor (col (d.endMap (r, true))) (E r) := fun r => by
    have hf : col (d.old r, false) = xor (col (d.old r, true)) (E r) := by
      simpa [TangleEnd.flip, hE₁, d.extendEdges_old] using hflip' (d.old r, true)
    show col (c₁.nextUpper.symm (d.old (c.nextUpper r)), false) = xor (col (d.old r, true)) (E r)
    rcases d.nextUpper_old h r with e | ⟨e, e'⟩
    · rw [← e, Equiv.symm_apply_apply, hf]
    · rw [← e', Equiv.symm_apply_apply, ← hf]
      have hq : E₁ d.snd = E r := by
        rw [hE₁, extendEdges, Function.update_self, ← e, Equiv.symm_apply_apply,
          d.old_injective.extend_apply]
      have hq' : col (d.snd, false) = xor (col (d.snd, true)) (E r) := by
        simpa [TangleEnd.flip, hq] using hflip' (d.snd, true)
      have es : c₁.sideEnd (c₁.isPositive d.snd) d.snd = (d.snd, true) := by simp [sideEnd]
      have ep : c₁.sideEnd (c₁.isPositive d.snd) d.fst = (d.old r, false) := by
        rw [sideEnd, d.isPositive_snd, ← e, Equiv.symm_apply_apply, e]
        cases c₁.isPositive d.fst <;> rfl
      have hr : E₁ (d.old r) = E r := d.extendEdges_old E r
      obtain ⟨A, B, a, b, -, hab, hcol, -⟩ := hfol' (c₁.isPositive d.snd)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [es, ep] at hcol
        rw [hq', hcol, hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [es, ep] at hcol
        rw [hcol, hr, hq']
  refine ⟨col ∘ d.endMap, fun a => ?_, fun j left => ?_⟩
  · obtain ⟨r, _ | _⟩ := a
    · simp [TangleEnd.flip, hkey]
    · exact hkey r
  · rcases eq_or_ne j d.low with rfl | hj
    · obtain ⟨A, B, a, b, e, -, -, x, hx⟩ := hfol' left
      exact ⟨x, by rw [e, ← hmap, List.map_append]; exact hx⟩
    · obtain ⟨x, hx⟩ := hfol _ (mem_sideWords_iff.2 ⟨j, left, rfl⟩)
      exact ⟨x, by rwa [d.sideWord_of_ne hj, hmap] at hx⟩

end BigonData

/-- The larger code of a bigon is simple. -/
theorem IsBigon.isSimple (hb : c.IsBigon c₁) (h : c.IsSimple) : c₁.IsSimple :=
  hb.nonempty_data.elim fun d => d.isSimple h

/-- Removing a bigon keeps the surface cut along the lower circles planar. -/
theorem IsBigon.isPlanar (hb : c.IsBigon c₁) (h : c.IsSimple) (h₁ : c₁.IsPlanar) : c.IsPlanar :=
  hb.nonempty_data.elim fun d => d.isPlanar h h₁

/-- Removing a bigon keeps both families planar. -/
theorem IsBigon.isPlanarPair (hb : c.IsBigon c₁) (h : c.IsSimple) (h₁ : c₁.IsPlanarPair) :
    c.IsPlanarPair :=
  ⟨hb.isPlanar h h₁.1, hb.swap.isPlanar h.swap h₁.2⟩

end Canon.CrossingCode
