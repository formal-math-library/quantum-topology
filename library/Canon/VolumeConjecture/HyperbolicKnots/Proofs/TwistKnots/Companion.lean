import Canon.Bridge.Proofs.KnotPolynomial.WhiteheadGrowth
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.TwistWord

/-!
# The double of a circle with kinks

The word of a clasp with all full twists turned into doubled kinks is compared with the Whitehead
double of a circle with `m` kinks.  This file lists the visits of the word and the edges of the
double, crossing by crossing.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.kinkWord`: the word of a circle with `m` kinks.
* `KashaevVolumeConjecture.TwistKnots.kinkedArc`: the same circle, cut open before its first kink.

## Main results

* `KashaevVolumeConjecture.TwistKnots.isIso_diagram`: a code whose edges follow a word is the
  diagram of the word.
* `KashaevVolumeConjecture.TwistKnots.edge_doubledKink`: the edges of a doubled kink.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord Canon

namespace KashaevVolumeConjecture.TwistKnots

variable (t : Bool) (m : ℕ)

/-- The signed Gauss word of a circle with `m` kinks. -/
def kinkWord : SignedWord where
  word := (List.range m).flatMap fun j => [entry j (!t), entry j t]
  signs := List.replicate m t

variable {t m}

/-- Kinks do not change the coloured Jones polynomials. -/
theorem coloredJones_kinkWord : (kinkWord t m).Valid ∧
    ∀ n : ℤ, (kinkWord t m).diagram.coloredJones n =
      (kinkWord t 0).diagram.coloredJones n := by
  induction m with
  | zero => exact ⟨List.Perm.refl _, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨h, e⟩ := ih
    have h₁ : (⟨(kinkWord t m).word ++ [], List.replicate m t⟩ : SignedWord).Valid := by
      simpa [kinkWord] using h
    have h₂ := coloredJones_insert_kink h₁ (!t) t
    have hW : kinkWord t (m + 1) = ⟨(kinkWord t m).word ++
        entry (List.replicate m t).length (!t) :: entry (List.replicate m t).length (!!t) :: [],
        List.replicate m t ++ [t]⟩ := by
      simp [kinkWord, List.range_succ, List.replicate_succ']
    rw [hW]
    refine ⟨h₂.1, fun n => (h₂.2 n).trans ?_⟩
    rw [List.append_nil]
    exact e n

/-- The slot by which a visit comes in, at a crossing of the given sign. -/
def inPort (positive b : Bool) : Fin 4 := if b then (if positive then 3 else 1) else 0

/-- The slot by which a visit goes out. -/
def outPort (positive b : Bool) : Fin 4 := if b then (if positive then 1 else 3) else 2

/-- An edge of the diagram of a word joins two entries next to each other. -/
theorem edge_diagram {W : SignedWord} (hW : W.Valid) {c c' : ℕ} {b b' : Bool} (hc : c < W.size)
    (hc' : c' < W.size) (h : W.nextVisit (entry c b) = entry c' b') :
    W.diagram.edge (⟨c, hc⟩, outPort W.signs[c] b) = (⟨c', hc'⟩, inPort W.signs[c'] b') := by
  have e : ∀ (c : ℕ) (hc : c < W.size) (b : Bool), visitCode ((⟨c, hc⟩, b) : Fin W.size × Bool) =
      entry c b := fun c hc b => by cases b <;> rfl
  have hn : W.gauss.next (⟨c, hc⟩, b) = (⟨c', hc'⟩, b') :=
    hW.next_eq_iff.1 ((congrArg _ (e c hc b)).trans (h.trans (e c' hc' b').symm))
  exact (W.gauss.edgeFun_outEnd (⟨c, hc⟩, b)).trans (congrArg _ hn)

/-- The entry after a place in a valid word, read from a function that lists the visits. -/
theorem nextVisit_entry {W : SignedWord} (hW : W.Valid) {f : ℕ → ℕ × Bool} {L : ℕ}
    (hf : W.word = (List.range L).map fun i => entry (f i).1 (f i).2) (hL : f L = f 0) {i : ℕ}
    (hi : i < L) : W.nextVisit (entry (f i).1 (f i).2) = entry (f (i + 1)).1 (f (i + 1)).2 := by
  have hlen : W.word.length = L := by simp [hf]
  have hget : ∀ i (hi : i < W.word.length), W.word[i] = entry (f i).1 (f i).2 :=
    fun i hi => by simp [hf]
  rw [← hget i (by omega), hW.nextVisit_eq (List.getElem_mem _),
    List.formPerm_apply_getElem _ hW.nodup, hget]
  rcases Nat.lt_or_ge (i + 1) L with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · obtain rfl : L = i + 1 := by omega
    rw [hlen, Nat.mod_self, hL]

/-- The diagram of a word is a given code if the edges of the code follow the word. -/
theorem isIso_diagram {W : SignedWord} (hW : W.Valid) (h0 : W.size ≠ 0) {U : UnorientedDiagram}
    (hU : U.numFreeCircles = 0) (e : Fin W.size ≃ Fin U.numCrossings) (r : Fin W.size → Bool)
    {f : ℕ → ℕ × Bool} {L : ℕ}
    (hf : W.word = (List.range L).map fun i => entry (f i).1 (f i).2) (hL : f L = f 0)
    (h : ∀ i < L, ∀ (c c' : Fin W.size), (c : ℕ) = (f i).1 → (c' : ℕ) = (f (i + 1)).1 →
      U.edge (e c, outPort W.signs[c] (f i).2 + if r c then 2 else 0) =
        (e c', inPort W.signs[c'] (f (i + 1)).2 + if r c' then 2 else 0)) :
    W.diagram.toUnorientedDiagram.IsIso U := by
  refine ⟨(if_neg h0).trans hU.symm, e, r, ?_⟩
  set φ : Fin W.size × Fin 4 → Fin U.numCrossings × Fin 4 :=
    fun x => (e x.1, x.2 + if r x.1 then 2 else 0)
  have hentry : ∀ v : Fin W.size × Bool, visitCode v = entry v.1 v.2 := fun v => by
    rcases v with ⟨c, _ | _⟩ <;> rfl
  have hinj : ∀ {c c' : ℕ} {b b' : Bool}, entry c b = entry c' b' → c = c' ∧ b = b' :=
    fun {c c' b b'} h => by cases b <;> cases b' <;> simp [entry] at h ⊢ <;> omega
  have key : ∀ v, U.edge (φ (W.gauss.outEnd v)) = φ (W.gauss.inEnd (W.gauss.next v)) := fun v => by
    obtain ⟨c, b⟩ := v
    rcases hn : W.gauss.next (c, b) with ⟨c', b'⟩
    have hv := hW.visitCode_mem (c, b)
    rw [hf, List.mem_map] at hv
    obtain ⟨i, hi, hv⟩ := hv
    obtain ⟨h1, h2⟩ := hinj (hv.trans (hentry (c, b)))
    have hn' := nextVisit_entry hW hf hL (List.mem_range.1 hi)
    rw [hv] at hn'
    obtain ⟨h3, h4⟩ := hinj (hn'.symm.trans ((hW.next_eq_iff.2 hn).trans (hentry (c', b'))))
    have := h i (List.mem_range.1 hi) c c' h1.symm h3.symm
    rw [h2, h4] at this
    exact this
  show ∀ x, φ (W.diagram.edge x) = U.edge (φ x)
  intro x
  rcases W.gauss.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have h1 := key (W.gauss.next.symm v)
    rw [Equiv.apply_symm_apply] at h1
    exact (congrArg φ (W.gauss.edgeFun_inEnd v)).trans
      ((U.edge_edge _).symm.trans (congrArg _ h1))
  · exact (congrArg φ (W.gauss.edgeFun_outEnd v)).trans (key v).symm

/-- Values in groups of four. -/
theorem map_range_four_mul {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.range (4 * m)).map f = (List.range m).flatMap fun j =>
      [f (4 * j), f (4 * j + 1), f (4 * j + 2), f (4 * j + 3)] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.range_succ, List.range_succ]
    simp [ih]

/-- Values in groups of four, the groups taken backwards. -/
theorem map_range_four_mul_reverse {α : Type*} (g : ℕ → ℕ → α) (m : ℕ) :
    (List.range (4 * m)).map (fun i => g (m - 1 - i / 4) (i % 4)) =
      (List.range m).reverse.flatMap fun j => [g j 0, g j 1, g j 2, g j 3] := by
  have h : (List.range m).map (fun i => m - 1 - i) = (List.range m).reverse := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [map_range_four_mul, ← h, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [show 4 * j / 4 = j by omega, show (4 * j + 1) / 4 = j by omega,
    show (4 * j + 2) / 4 = j by omega, show (4 * j + 3) / 4 = j by omega,
    show 4 * j % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega,
    show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 3) % 4 = 3 by omega]

/-- The visits of the word with all full twists turned into doubled kinks, in their order. -/
def doubleVisit (t : Bool) (m i : ℕ) : ℕ × Bool :=
  if i = 0 then (2 * m, true)
  else if i ≤ 4 * m then
    let j := (i - 1) / 4
    [(2 * j + 1, !t), (2 * m + 3 + 2 * j, !t), (2 * m + 3 + 2 * j, t), (2 * j, t)].getD
      ((i - 1) % 4) (0, t)
  else if i = 4 * m + 1 then (2 * m, false)
  else if i = 4 * m + 2 then (2 * m + 1, true)
  else if i ≤ 8 * m + 2 then
    let j := m - 1 - (i - 4 * m - 3) / 4
    [(2 * m + 2 + 2 * j, t), (2 * j + 1, t), (2 * j, !t), (2 * m + 2 + 2 * j, !t)].getD
      ((i - 4 * m - 3) % 4) (0, t)
  else if i = 8 * m + 3 then (2 * m + 1, false)
  else (2 * m, true)

/-- The list of visits belongs to the word. -/
theorem twistWord_self_word : (twistWord t m m).word =
    (List.range (8 * m + 4)).map fun i =>
      entry (doubleVisit t m i).1 (doubleVisit t m i).2 := by
  have h₀ : (List.range 1).map (fun i => entry (doubleVisit t m i).1 (doubleVisit t m i).2) =
      [entry (2 * m) true] := rfl
  have h₁ : (List.range (4 * m)).map (fun i => entry (doubleVisit t m (1 + i)).1
      (doubleVisit t m (1 + i)).2) = front t m m := by
    rw [map_range_four_mul (fun i => entry (doubleVisit t m (1 + i)).1 (doubleVisit t m (1 + i)).2),
      front]
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [if_pos hj]
    have : ∀ r < 4, doubleVisit t m (1 + (4 * j + r)) =
        [(2 * j + 1, !t), (2 * m + 3 + 2 * j, !t), (2 * m + 3 + 2 * j, t), (2 * j, t)].getD r
          (0, t) := fun r hr => by
      rw [doubleVisit, if_neg (by omega), if_pos (by omega),
        show (1 + (4 * j + r) - 1) / 4 = j by omega, show (1 + (4 * j + r) - 1) % 4 = r by omega]
    have h0 := this 0 (by omega)
    rw [add_zero] at h0
    rw [h0, this 1 (by omega), this 2 (by omega), this 3 (by omega)]
    rfl
  have h₂ : (List.range 2).map (fun i => entry (doubleVisit t m (1 + (4 * m + i))).1
      (doubleVisit t m (1 + (4 * m + i))).2) = [entry (2 * m) false, entry (2 * m + 1) true] := by
    simp [doubleVisit, List.range_succ, show 1 + 4 * m = 4 * m + 1 by ring,
      show 1 + (4 * m + 1) = 4 * m + 2 by ring]
  have h₃ : (List.range (4 * m)).map (fun i => entry (doubleVisit t m (1 + (4 * m + (2 + i)))).1
      (doubleVisit t m (1 + (4 * m + (2 + i)))).2) = back t m m := by
    let g : ℕ → ℕ → ℕ := fun j r =>
      let v := [(2 * m + 2 + 2 * j, t), (2 * j + 1, t), (2 * j, !t),
        (2 * m + 2 + 2 * j, !t)].getD r (0, t)
      entry v.1 v.2
    have : ∀ i ∈ List.range (4 * m), entry (doubleVisit t m (1 + (4 * m + (2 + i)))).1
        (doubleVisit t m (1 + (4 * m + (2 + i)))).2 = g (m - 1 - i / 4) (i % 4) := fun i hi => by
      have hi := List.mem_range.1 hi
      rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show 1 + (4 * m + (2 + i)) - 4 * m - 3 = i by omega]
    refine (List.map_congr_left this).trans ((map_range_four_mul_reverse g m).trans ?_)
    rw [back]
    refine List.flatMap_congr fun j hj => ?_
    rw [if_pos (List.mem_range.1 (List.mem_reverse.1 hj))]
    rfl
  have h₄ : (List.range 1).map (fun i => entry (doubleVisit t m (1 + (4 * m + (2 + (4 * m + i))))).1
      (doubleVisit t m (1 + (4 * m + (2 + (4 * m + i))))).2) = [entry (2 * m + 1) false] := by
    have : doubleVisit t m (1 + (4 * m + (2 + (4 * m + 0)))) = (2 * m + 1, false) := by
      rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    show [entry _ _] = _
    rw [this]
  rw [show 8 * m + 4 = 1 + (4 * m + (2 + (4 * m + 1))) by ring, List.range_add, List.range_add,
    List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]
  rw [h₀, h₁, h₂, h₃, h₄]
  simp [twistWord]

/-- The visits of the word of a circle with kinks, in their order. -/
def kinkVisit (t : Bool) (m i : ℕ) : ℕ × Bool := (i % (2 * m) / 2, if i % 2 = 0 then !t else t)

/-- The list of visits belongs to the word. -/
theorem kinkWord_word : (kinkWord t m).word =
    (List.range (2 * m)).map fun i => entry (kinkVisit t m i).1 (kinkVisit t m i).2 := by
  rw [map_range_two_mul (fun i => entry (kinkVisit t m i).1 (kinkVisit t m i).2), kinkWord]
  refine List.flatMap_congr fun j hj => ?_
  have hj := List.mem_range.1 hj
  simp [kinkVisit, Nat.mod_eq_of_lt (show 2 * j < 2 * m by omega),
    Nat.mod_eq_of_lt (show 2 * j + 1 < 2 * m by omega), show (2 * j + 1) / 2 = j by omega]

/-- A circle with `m` kinks has `m` crossings. -/
theorem size_kinkWord : (kinkWord t m).size = m := List.length_replicate ..

/-- All kinks have the same sign. -/
theorem signs_kinkWord {j : ℕ} (hj : j < (kinkWord t m).size) : (kinkWord t m).signs[j] = t :=
  List.getElem_replicate ..

/-- The edges of a circle with kinks: within a kink and from a kink to the next one. -/
theorem edge_kinkWord (j : Fin (kinkWord t m).size) :
    (kinkWord t m).diagram.edge (j, outPort t (!t)) = (j, inPort t t) ∧
    ∀ j' : Fin (kinkWord t m).size, (j' : ℕ) = (j + 1) % m →
      (kinkWord t m).diagram.edge (j, outPort t t) = (j', inPort t (!t)) := by
  have hV := (coloredJones_kinkWord (t := t) (m := m)).1
  have hj : (j : ℕ) < m := j.isLt.trans_eq size_kinkWord
  have hL : kinkVisit t m (2 * m) = kinkVisit t m 0 := by simp [kinkVisit]
  have h₀ : kinkVisit t m (2 * j) = ((j : ℕ), !t) := by
    simp [kinkVisit, Nat.mod_eq_of_lt (show 2 * (j : ℕ) < 2 * m by omega)]
  have h₁ : kinkVisit t m (2 * j + 1) = ((j : ℕ), t) := by
    simp [kinkVisit, Nat.mod_eq_of_lt (show 2 * (j : ℕ) + 1 < 2 * m by omega)]
    omega
  have h₂ : kinkVisit t m (2 * j + 1 + 1) = ((j + 1) % m, !t) := by
    rw [kinkVisit, show 2 * (j : ℕ) + 1 + 1 = 2 * (j + 1) by ring, Nat.mul_mod_mul_left]
    simp
  have n₁ := nextVisit_entry hV kinkWord_word hL (i := 2 * j) (by omega)
  have n₂ := nextVisit_entry hV kinkWord_word hL (i := 2 * j + 1) (by omega)
  rw [h₀, h₁] at n₁
  rw [h₁, h₂] at n₂
  have e₁ := edge_diagram hV j.isLt j.isLt n₁
  simp only [signs_kinkWord] at e₁
  refine ⟨e₁, fun j' hj' => ?_⟩
  rw [← hj'] at n₂
  have e₂ := edge_diagram hV j.isLt j'.isLt n₂
  simp only [signs_kinkWord] at e₂
  exact e₂

/-- A circle with kinks, cut open before its first kink. -/
noncomputable def kinkedArc (t : Bool) {m : ℕ} (hm : 0 < m) : CutDiagram :=
  UnorientedDiagram.cutAt (isKnotDiagram (coloredJones_kinkWord (t := t) (m := m)).1)
    (⟨0, hm.trans_eq size_kinkWord.symm⟩, inPort t (!t))

variable (hm : 0 < m)

/-- The edges of a circle with kinks that is cut open. -/
theorem edge_kinkedArc (j : Fin (kinkWord t m).size) :
    (kinkedArc t hm).edge (.inl (j, outPort t (!t))) = .inl (j, inPort t t) ∧
    (∀ j' : Fin (kinkWord t m).size, (j' : ℕ) = j + 1 →
      (kinkedArc t hm).edge (.inl (j, outPort t t)) = .inl (j', inPort t (!t))) ∧
    ((j : ℕ) + 1 = m → (kinkedArc t hm).edge (.inl (j, outPort t t)) = .inr 0) ∧
    ((j : ℕ) = 0 → (kinkedArc t hm).edge (.inl (j, inPort t (!t))) = .inr 1) := by
  set D := (kinkWord t m).diagram
  set x₀ : Fin D.numCrossings × Fin 4 := (⟨0, hm.trans_eq size_kinkWord.symm⟩, inPort t (!t))
    with hx₀
  have hport : outPort t (!t) ≠ inPort t (!t) ∧ outPort t t ≠ inPort t (!t) ∧
      outPort t (!t) ≠ outPort t t := by cases t <;> decide
  obtain ⟨h₁, h₂⟩ := edge_kinkWord j
  have hx : D.edge x₀ = (⟨m - 1, by show m - 1 < (kinkWord t m).size; rw [size_kinkWord]; omega⟩,
      outPort t t) := by
    have := (edge_kinkWord (t := t) (m := m) ⟨m - 1, by rw [size_kinkWord]; omega⟩).2
      ⟨0, hm.trans_eq size_kinkWord.symm⟩ (by simp [Nat.sub_add_cancel hm])
    exact (congrArg D.edge this.symm).trans (D.edge_edge _)
  refine ⟨?_, fun j' hj' => ?_, fun hj => ?_, fun hj => ?_⟩
  · exact (UnorientedDiagram.cutStep_inl_of_ne (fun e => hport.1 (congrArg Prod.snd e))
      fun e => hport.2.2 (congrArg Prod.snd (e.trans hx))).trans (congrArg Sum.inl h₁)
  · have hj'm : (j' : ℕ) < m := j'.isLt.trans_eq size_kinkWord
    refine (UnorientedDiagram.cutStep_inl_of_ne (fun e => hport.2.1 (congrArg Prod.snd e))
      fun e => ?_).trans (congrArg Sum.inl (h₂ j' (by rw [← hj', Nat.mod_eq_of_lt hj'm])))
    have := congrArg (fun y => (y.1 : ℕ)) (e.trans hx)
    simp only at this
    omega
  · have : ((j, outPort t t) : Fin D.numCrossings × Fin 4) = D.edge x₀ := by
      rw [hx]
      exact Prod.ext (Fin.ext (by simp; omega)) rfl
    exact (congrArg (fun y => (kinkedArc t hm).edge (.inl y)) this).trans
      UnorientedDiagram.cutStep_inl_edge
  · have : ((j, inPort t (!t)) : Fin D.numCrossings × Fin 4) = x₀ := Prod.ext (Fin.ext hj) rfl
    exact (congrArg (fun y => (kinkedArc t hm).edge (.inl y)) this).trans
      UnorientedDiagram.cutStep_inl_self

/-- The place in the grid of a doubled kink of the crossing of the first strand with the second
one, first in the direction of the first strand. -/
def firstPlace (t : Bool) : Fin 2 × Fin 2 := if t then (0, 0) else (1, 0)

/-- The place of the crossing of the first strand with itself. -/
def innerPlace (t : Bool) : Fin 2 × Fin 2 := if t then (0, 1) else (0, 0)

/-- The place of the last crossing of the first strand with the second one. -/
def lastPlace (t : Bool) : Fin 2 × Fin 2 := if t then (1, 1) else (0, 1)

/-- The place of the crossing of the second strand with itself. -/
def outerPlace (t : Bool) : Fin 2 × Fin 2 := if t then (1, 0) else (1, 1)

/-- The edges of a doubled kink. -/
theorem edge_doubledKink (j : Fin (kinkWord t m).size) :
    let K := kinkedArc t hm
    let x : Fin 2 × Fin 2 → Fin (K.whiteheadDouble true).numCrossings :=
      fun p => K.doubleIndex (.inl (j, p))
    (K.whiteheadDouble true).edge (x (firstPlace t), outPort t (!t)) =
        (x (innerPlace t), inPort t (!t)) ∧
    (K.whiteheadDouble true).edge (x (innerPlace t), outPort t (!t)) =
        (x (innerPlace t), inPort t t) ∧
    (K.whiteheadDouble true).edge (x (innerPlace t), outPort t t) =
        (x (lastPlace t), inPort t t) ∧
    (K.whiteheadDouble true).edge (x (outerPlace t), inPort t t) =
        (x (firstPlace t), outPort t t) ∧
    (K.whiteheadDouble true).edge (x (firstPlace t), inPort t t) =
        (x (lastPlace t), outPort t (!t)) ∧
    (K.whiteheadDouble true).edge (x (lastPlace t), inPort t (!t)) =
        (x (outerPlace t), outPort t (!t)) := by
  intro K x
  have hU : ∀ (p : Fin 2 × Fin 2) (s : Fin 4), (K.whiteheadDouble true).edge (x p, s) =
      K.doubleSlot true (K.cableStep 2 (.inl (.inl ((j, p), s)))) := fun p s =>
    K.edge_doubleSlot true (.inl (.inl ((j, p), s)))
  have h₁ := (edge_kinkedArc (t := t) hm j).1
  have h₂ : K.edge (.inl (j, inPort t t)) = .inl (j, outPort t (!t)) := by
    rw [← h₁]
    exact K.edge_edge _
  simp only [hU]
  cases t
  · refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
    · exact congrArg (fun y => K.doubleSlot true (K.port y 0)) h₁
    · exact congrArg (fun y => K.doubleSlot true (K.port y 0)) h₂
  · refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
    · exact congrArg (fun y => K.doubleSlot true (K.port y 0)) h₁
    · exact congrArg (fun y => K.doubleSlot true (K.port y 0)) h₂

/-- The edges from a doubled kink to the next one. -/
theorem edge_nextKink (j j' : Fin (kinkWord t m).size) (hj : (j' : ℕ) = j + 1) :
    let K := kinkedArc t hm
    let x : Fin (kinkWord t m).size → Fin 2 × Fin 2 → Fin (K.whiteheadDouble true).numCrossings :=
      fun j p => K.doubleIndex (.inl (j, p))
    (K.whiteheadDouble true).edge (x j (lastPlace t), outPort t t) =
        (x j' (firstPlace t), inPort t (!t)) ∧
    (K.whiteheadDouble true).edge (x j' (outerPlace t), inPort t (!t)) =
        (x j (outerPlace t), outPort t t) := by
  intro K x
  have hU : ∀ (j : Fin (kinkWord t m).size) (p : Fin 2 × Fin 2) (s : Fin 4),
      (K.whiteheadDouble true).edge (x j p, s) =
      K.doubleSlot true (K.cableStep 2 (.inl (.inl ((j, p), s)))) := fun j p s =>
    K.edge_doubleSlot true (.inl (.inl ((j, p), s)))
  have h₁ := (edge_kinkedArc (t := t) hm j).2.1 j' hj
  have h₂ : K.edge (.inl (j', inPort t (!t))) = .inl (j, outPort t t) := by
    rw [← h₁]
    exact K.edge_edge _
  simp only [hU]
  cases t
  · exact ⟨congrArg (fun y => K.doubleSlot true (K.port y 0)) h₁,
      congrArg (fun y => K.doubleSlot true (K.port y 0)) h₂⟩
  · exact ⟨congrArg (fun y => K.doubleSlot true (K.port y 0)) h₁,
      congrArg (fun y => K.doubleSlot true (K.port y 0)) h₂⟩

/-- The edges from the last doubled kink to the clasp. -/
theorem edge_lastKink (j : Fin (kinkWord t m).size) (hj : (j : ℕ) + 1 = m) :
    let K := kinkedArc t hm
    let x : Fin 2 × Fin 2 → Fin (K.whiteheadDouble true).numCrossings :=
      fun p => K.doubleIndex (.inl (j, p))
    (K.whiteheadDouble true).edge (x (lastPlace t), outPort t t) = (K.doubleIndex (.inr 0), 0) ∧
    (K.whiteheadDouble true).edge (K.doubleIndex (.inr 1), 1) =
      (x (outerPlace t), outPort t t) := by
  intro K x
  have h₁ := (edge_kinkedArc (t := t) hm j).2.2.1 hj
  have h₂ : K.edge (.inr 0) = .inl (j, outPort t t) := by
    rw [← h₁]
    exact K.edge_edge _
  have e₁ := K.edge_doubleSlot true (.inl (.inl ((j, lastPlace t), outPort t t)))
  have e₂ := K.edge_doubleSlot true (.inr (.inl 1))
  have e₃ : K.cableStep 2 (.inr (.inl 1)) = K.port (K.edge (.inr 0)) 0 := rfl
  have e₄ : K.cableStep 2 (.inl (.inl ((j, lastPlace t), outPort t t))) =
      K.port (K.edge (.inl (j, outPort t t))) 0 := by cases t <;> rfl
  refine ⟨e₁.trans (congrArg _ (e₄.trans (congrArg (fun y => K.port y 0) h₁))),
    e₂.trans (congrArg _ (e₃.trans (congrArg (fun y => K.port y 0) h₂)) |>.trans ?_)⟩
  cases t <;> rfl

/-- The edges from the first doubled kink to the clasp. -/
theorem edge_firstKink (j : Fin (kinkWord t m).size) (hj : (j : ℕ) = 0) :
    let K := kinkedArc t hm
    let x : Fin 2 × Fin 2 → Fin (K.whiteheadDouble true).numCrossings :=
      fun p => K.doubleIndex (.inl (j, p))
    (K.whiteheadDouble true).edge (K.doubleIndex (.inr 0), 3) =
      (x (firstPlace t), inPort t (!t)) ∧
    (K.whiteheadDouble true).edge (x (outerPlace t), inPort t (!t)) =
      (K.doubleIndex (.inr 1), 2) := by
  intro K x
  have h₁ := (edge_kinkedArc (t := t) hm j).2.2.2 hj
  have h₂ : K.edge (.inr 1) = .inl (j, inPort t (!t)) := by
    rw [← h₁]
    exact K.edge_edge _
  have e₁ := K.edge_doubleSlot true (.inl (.inl ((j, outerPlace t), inPort t (!t))))
  have e₂ := K.edge_doubleSlot true (.inr (.inr 0))
  have e₃ : K.cableStep 2 (.inr (.inr 0)) = K.port (K.edge (.inr 1)) 0 := rfl
  have e₄ : K.cableStep 2 (.inl (.inl ((j, outerPlace t), inPort t (!t)))) =
      K.port (K.edge (.inl (j, inPort t (!t)))) 0 := by cases t <;> rfl
  refine ⟨e₂.trans (congrArg _ (e₃.trans (congrArg (fun y => K.port y 0) h₂)) |>.trans ?_),
    e₁.trans (congrArg _ (e₄.trans (congrArg (fun y => K.port y 0) h₁)))⟩
  cases t <;> rfl

/-- The visits of the first pass through a doubled kink. -/
theorem doubleVisit_front {j : ℕ} (hj : j < m) :
    doubleVisit t m (4 * j + 1) = (2 * j + 1, !t) ∧
    doubleVisit t m (4 * j + 1 + 1) = (2 * m + 3 + 2 * j, !t) ∧
    doubleVisit t m (4 * j + 1 + 1 + 1) = (2 * m + 3 + 2 * j, t) ∧
    doubleVisit t m (4 * j + 1 + 1 + 1 + 1) = (2 * j, t) := by
  have : ∀ r < 4, doubleVisit t m (4 * j + r + 1) =
      [(2 * j + 1, !t), (2 * m + 3 + 2 * j, !t), (2 * m + 3 + 2 * j, t), (2 * j, t)].getD r
        (0, t) := fun r hr => by
    rw [doubleVisit, if_neg (by omega), if_pos (by omega),
      show (4 * j + r + 1 - 1) / 4 = j by omega, show (4 * j + r + 1 - 1) % 4 = r by omega]
  exact ⟨this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)⟩

/-- The visits of the second pass through a doubled kink. -/
theorem doubleVisit_back {j k : ℕ} (hj : j + k + 1 = m) :
    doubleVisit t m (4 * m + 3 + 4 * k) = (2 * m + 2 + 2 * j, t) ∧
    doubleVisit t m (4 * m + 3 + 4 * k + 1) = (2 * j + 1, t) ∧
    doubleVisit t m (4 * m + 3 + 4 * k + 1 + 1) = (2 * j, !t) ∧
    doubleVisit t m (4 * m + 3 + 4 * k + 1 + 1 + 1) = (2 * m + 2 + 2 * j, !t) := by
  have : ∀ r < 4, doubleVisit t m (4 * m + 3 + 4 * k + r) =
      [(2 * m + 2 + 2 * j, t), (2 * j + 1, t), (2 * j, !t), (2 * m + 2 + 2 * j, !t)].getD r
        (0, t) := fun r hr => by
    rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), show m - 1 - (4 * m + 3 + 4 * k + r - 4 * m - 3) / 4 = j by omega,
      show (4 * m + 3 + 4 * k + r - 4 * m - 3) % 4 = r by omega]
  exact ⟨this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)⟩

/-- The visits of the clasp. -/
theorem doubleVisit_clasp (t : Bool) (m : ℕ) :
    doubleVisit t m 0 = (2 * m, true) ∧ doubleVisit t m (4 * m + 1) = (2 * m, false) ∧
    doubleVisit t m (4 * m + 1 + 1) = (2 * m + 1, true) ∧
    doubleVisit t m (8 * m + 3) = (2 * m + 1, false) ∧
    doubleVisit t m (8 * m + 4) = (2 * m, true) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]
  · rw [doubleVisit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

/-- The signs of the crossings of the double: those of the two strands with each other, of the
clasp, and of the strands with themselves. -/
theorem signs_twistWord_self {c : ℕ} (hc : c < (twistWord t m m).signs.length) :
    (twistWord t m m).signs[c] =
      if c < 2 * m then !t else if c < 2 * m + 2 then false else t := by
  simp only [twistWord] at hc ⊢
  split_ifs with h₁ h₂
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using h₁),
      List.getElem_replicate]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have : c - 2 * m = 0 ∨ c - 2 * m = 1 := by omega
    rcases this with h | h <;> simp [h]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- The number of a crossing of the double in the word. -/
def doubleNumber (t : Bool) (m j : ℕ) (p : Fin 2 × Fin 2) : ℕ :=
  if p = firstPlace t then 2 * j + 1 else if p = innerPlace t then 2 * m + 3 + 2 * j
  else if p = lastPlace t then 2 * j else 2 * m + 2 + 2 * j

end KashaevVolumeConjecture.TwistKnots
