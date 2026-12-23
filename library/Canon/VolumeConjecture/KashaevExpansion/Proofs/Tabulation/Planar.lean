import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.LinkPoly.JonesTableNat
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Planarity of signed Gauss words

The diagram of a valid word is planar exactly when the faces of its shadow, counted on natural
numbers, are two more than its crossings.

* `VolumeConjecture.Expansion.SignedWord.Valid.getD_pairing`: a valid word read as a Gauss diagram.
* `VolumeConjecture.Expansion.SignedWord.isPlanar_diagram_iff`: the equivalence.
* `VolumeConjecture.Expansion.SignedWord.IsPlanarWord.isPlanar_diagram`: a word checked to be
  planar has a planar diagram.
-/

namespace VolumeConjecture.Expansion.SignedWord

open Canon

/-! ### The walk round one cycle -/

/-- A walk that finds nothing below its first point finds nothing below it later. -/
theorem le_iterate_of_isLeastOnCycle {f : ℕ → ℕ} {x : ℕ} (fuel : ℕ) {j : ℕ} (hj : 0 < j)
    (hlow : ∀ i < j, x ≤ f^[i] x) (h : isLeastOnCycle f x fuel (f^[j] x) = true) :
    ∀ i < j + fuel, x ≤ f^[i] x := by
  induction fuel generalizing j with
  | zero => exact fun i hi => hlow i (by omega)
  | succ fuel ih =>
    rw [isLeastOnCycle] at h
    split_ifs at h with h1 h2
    · intro i _
      rw [← Function.IsPeriodicPt.iterate_mod_apply (n := j) h2 i]
      exact hlow _ (Nat.mod_lt _ hj)
    · intro i hi
      refine ih (Nat.succ_pos j) (fun i hi => ?_) (by rwa [Function.iterate_succ_apply']) i
        (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hlow i hi
      · exact not_lt.1 h1

/-- A walk round a cycle with nothing below its first point finds nothing. -/
theorem isLeastOnCycle_of_le {f : ℕ → ℕ} {x : ℕ} (h : ∀ i, x ≤ f^[i] x) (fuel j : ℕ) :
    isLeastOnCycle f x fuel (f^[j] x) = true := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    rw [isLeastOnCycle]
    split_ifs with h1 h2
    · exact absurd (h j) (not_le.2 h1)
    · rfl
    · rw [← Function.iterate_succ_apply' f j x]
      exact ih (j + 1)

/-- The cycles of a permutation, counted on numbers by the walks that stop at their return. -/
theorem numCycles_eq_countP {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {r : α → ℕ} {N : ℕ} (f : ℕ → ℕ) (hr : Function.Injective r) (hlt : ∀ a, r a < N)
    (hcard : Fintype.card α = N) (h : ∀ a, r (σ a) = f (r a)) :
    _root_.Diagram.numCycles σ =
      (List.range N).countP fun x => isLeastOnCycle f x N (f x) := by
  classical
  have hit : ∀ (i : ℕ) a, r ((σ ^ i) a) = f^[i] (r a) := fun i => by
    induction i with
    | zero => exact fun a => rfl
    | succ i ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, h, ih, Function.iterate_succ_apply']
  have key : ∀ a, _root_.Diagram.orbitLeast σ r a N a = true ↔
      isLeastOnCycle f (r a) N (f (r a)) = true := by
    intro a
    rw [_root_.Diagram.orbitLeast_eq_true_iff]
    simp only [Equiv.Perm.iterate_eq_pow, hit]
    constructor
    · intro hle
      refine isLeastOnCycle_of_le (fun i => ?_) N 1
      obtain ⟨m, hm, he⟩ := _root_.Diagram.exists_lt_card_pow_eq_of_sameCycle
        (show σ.SameCycle a ((σ ^ i) a) from ⟨i, by simp⟩)
      rw [← hit i, ← he, hit]
      exact hle m (hcard ▸ hm)
    · intro hl i hi
      exact le_iterate_of_isLeastOnCycle N (j := 1) one_pos
        (fun i hi => by obtain rfl : i = 0 := (by omega); rfl) hl i (by omega)
  rw [_root_.Diagram.numCycles_eq_card_orbitLeast σ r hr, hcard, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun a _ => r a) (fun a ha => ?_) (fun a _ b _ hab => hr hab)
    (fun x hx => ?_)
  · rw [Finset.mem_filter] at ha
    simp [hlt a, (key a).1 ha.2]
  · obtain ⟨hxN, hx⟩ : x < N ∧ isLeastOnCycle f x N (f x) = true := by simpa using hx
    obtain ⟨a, rfl⟩ : ∃ a, r a = x := by
      have hb : Function.Bijective fun a => (⟨r a, hlt a⟩ : Fin N) :=
        (Fintype.bijective_iff_injective_and_card _).2
          ⟨fun a b hab => hr (congrArg Fin.val hab), by rw [hcard, Fintype.card_fin]⟩
      obtain ⟨a, ha⟩ := hb.2 ⟨x, hxN⟩
      exact ⟨a, congrArg Fin.val ha⟩
    exact ⟨a, by simp [(key a).2 hx], rfl⟩

/-! ### A valid word as a Gauss diagram -/

variable {W : SignedWord}

/-- The entry of a word that stands for a visit. -/
def visitCode {n : ℕ} (v : Fin n × Bool) : ℕ := 2 * v.1 + if v.2 = true then 1 else 0

/-- The position of a visit in a word. -/
def position (W : SignedWord) (v : Fin W.size × Bool) : ℕ := W.word.idxOf (visitCode v)

/-- A valid word has two entries for each crossing. -/
theorem Valid.length_word (h : W.Valid) : W.word.length = 2 * W.size := by
  simpa using h.length_eq

/-- A valid word has no entry twice. -/
theorem Valid.nodup (h : W.Valid) : W.word.Nodup := h.nodup_iff.2 List.nodup_range

/-- The entry of every visit occurs in a valid word. -/
theorem Valid.visitCode_mem (h : W.Valid) (v : Fin W.size × Bool) : visitCode v ∈ W.word := by
  rw [h.mem_iff, List.mem_range]
  have := v.1.isLt
  rcases v with ⟨a, _ | _⟩ <;> simp [visitCode] at *
  omega

/-- The position of a visit is in the word. -/
theorem Valid.position_lt (h : W.Valid) (v : Fin W.size × Bool) :
    W.position v < 2 * W.size :=
  (List.idxOf_lt_length_of_mem (h.visitCode_mem v)).trans_eq h.length_word

/-- The entry at the position of a visit. -/
theorem Valid.getD_position (h : W.Valid) (v : Fin W.size × Bool) :
    W.word.getD (W.position v) 0 = visitCode v := by
  rw [List.getD_eq_getElem?_getD, position,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (h.visitCode_mem v)), Option.getD_some]
  exact List.getElem_idxOf _

/-- The entries determine the visits. -/
theorem visitCode_injective {n : ℕ} : Function.Injective (visitCode (n := n)) := by
  rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;> simp [visitCode] at h ⊢ <;> omega

/-- Different visits are at different positions. -/
theorem Valid.position_injective (h : W.Valid) : Function.Injective W.position := fun v w he =>
  visitCode_injective (by rw [← h.getD_position v, he, h.getD_position])

/-- Every position of a valid word is that of a visit. -/
theorem Valid.exists_position_eq (h : W.Valid) {k : ℕ} (hk : k < 2 * W.size) :
    ∃ v, W.position v = k := by
  have hk' : k < W.word.length := h.length_word.symm ▸ hk
  have hx : W.word[k] < 2 * W.size := List.mem_range.1 (h.mem_iff.1 (List.getElem_mem hk'))
  refine ⟨(⟨W.word[k] / 2, by omega⟩, decide (W.word[k] % 2 = 1)), ?_⟩
  have : visitCode ((⟨W.word[k] / 2, by omega⟩ : Fin W.size), decide (W.word[k] % 2 = 1)) =
      W.word[k] := by
    simp only [visitCode, decide_eq_true_eq]
    split_ifs <;> omega
  rw [position, this]
  exact h.nodup.idxOf_getElem k hk'

/-- The visits of a valid word, with their entries. -/
theorem Valid.map_visits (h : W.Valid) : W.visits.map visitCode = W.word := by
  rw [visits, List.map_filterMap]
  refine (List.filterMap_congr fun x hx => ?_).trans (List.filterMap_some (l := W.word))
  have : x < 2 * W.size := List.mem_range.1 (h.mem_iff.1 hx)
  rw [dif_pos (by omega : x / 2 < W.size)]
  simp only [Option.map_some, visitCode, beq_iff_eq]
  split_ifs <;> simp <;> omega

/-- Every visit is one of the visits of a valid word. -/
theorem Valid.mem_visits (h : W.Valid) (v : Fin W.size × Bool) : v ∈ W.visits := by
  have hv := h.visitCode_mem v
  rw [← h.map_visits, List.mem_map] at hv
  obtain ⟨w, hw, e⟩ := hv
  rwa [← visitCode_injective e]

/-- The Gauss diagram read off the diagram of a word is that of the word. -/
theorem gaussDiagram_diagram (W : SignedWord) : W.diagram.gaussDiagram = W.gauss :=
  W.gauss.gaussDiagram_toLinkDiagram_eq

/-- The step along the knot is the step along the word. -/
theorem Valid.position_next (h : W.Valid) (v : Fin W.size × Bool) :
    W.position (W.gauss.next v) = (W.position v + 1) % (2 * W.size) := by
  have hm := h.map_visits
  have hlen : W.visits.length = 2 * W.size := by
    rw [← h.length_word, ← hm, List.length_map]
  have hnd : W.visits.Nodup := List.Nodup.of_map visitCode (hm.symm ▸ h.nodup)
  have hget : ∀ (i : ℕ) (hi : i < W.visits.length), W.position W.visits[i] = i := by
    intro i hi
    have hi' : i < W.word.length := by rw [h.length_word]; omega
    have : visitCode W.visits[i] = W.word[i] := by simp [← hm]
    rw [position, this]
    exact h.nodup.idxOf_getElem i hi'
  have hi : W.position v < W.visits.length := hlen ▸ h.position_lt v
  have hv : W.visits[W.position v] = v := h.position_injective (hget _ hi)
  have hf : W.visits.formPerm W.visits[W.position v] = _ := List.formPerm_apply_getElem _ hnd _ hi
  rw [hv] at hf
  show W.position (W.visits.formPerm v) = _
  rw [hf, hget]
  rw [hlen]

/-- The pairing takes the position of a visit to that of the other visit of its crossing. -/
theorem Valid.getD_pairing (h : W.Valid) (a : Fin W.size) (b : Bool) :
    W.pairing.getD (W.position (a, b)) 0 = W.position (a, !b) := by
  have hlt := List.idxOf_lt_length_of_mem (h.visitCode_mem (a, b))
  rw [pairing, List.getD_eq_getElem?_getD, List.getElem?_map, position,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  simp only [position]
  rw [List.getElem_idxOf]
  cases b <;> simp [visitCode]

/-- The entry at the place of a first end among the first ends before it. -/
theorem getD_map_filter_range {β : Type*} (P : ℕ → Bool) (g : ℕ → β) (d : β) {N f : ℕ}
    (hf : f < N) (hP : P f = true) :
    (((List.range N).filter P).map g).getD ((List.range f).countP P) d = g f := by
  rw [show N = f + (N - f - 1 + 1) by omega, List.range_add, List.filter_append, List.map_append,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [List.countP_eq_length_filter]),
    List.countP_eq_length_filter, List.length_map, Nat.sub_self, List.range_succ_eq_map]
  simp [hP]

/-- The sense read at a visit, found in the list of senses. -/
theorem Valid.getD_senses (h : W.Valid) (a : Fin W.size) (b : Bool) :
    W.senses.getD (chordIndex W.pairing (W.position (a, b))) false =
      (W.signs[a] == if W.position (a, b) < W.position (a, !b) then b else !b) := by
  have hne : W.position (a, b) ≠ W.position (a, !b) := fun he => by
    simpa using h.position_injective he
  rw [senses, chordIndex, h.getD_pairing]
  have first : ∀ c : Bool, W.position (a, c) < W.position (a, !c) →
      (((List.range W.word.length).filter fun k => k < W.pairing.getD k 0).map fun k =>
        W.signs.getD (W.word.getD k 0 / 2) false == decide (W.word.getD k 0 % 2 = 1)).getD
        ((List.range (W.position (a, c))).countP fun i => i < W.pairing.getD i 0) false =
        (W.signs[a] == c) := by
    intro c hc
    rw [getD_map_filter_range (fun k => decide (k < W.pairing.getD k 0))
      (fun k => W.signs.getD (W.word.getD k 0 / 2) false == decide (W.word.getD k 0 % 2 = 1))
      false (f := W.position (a, c)) (List.idxOf_lt_length_of_mem (h.visitCode_mem _))
      (by rw [h.getD_pairing]; simpa using hc)]
    simp only [h.getD_position]
    cases c <;> simp [visitCode, Nat.mul_add_div]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le, first b hlt, if_pos hlt]
  · rw [min_eq_right hlt.le, first (!b) (by rwa [Bool.not_not]), if_neg hlt.not_gt]

/-! ### Faces and pieces -/

/-- The number of a dart of the diagram: twice the position of its visit, one more if the knot
leaves along it. -/
def endNumber (W : SignedWord) (x : Fin W.size × Fin 4) : ℕ :=
  2 * W.position (x.1, ![false, true, false, true] x.2) +
    if ![false, W.gauss.isPositive x.1, true, !W.gauss.isPositive x.1] x.2 = true then 1 else 0

/-- The number of an entrance. -/
theorem endNumber_inEnd (W : SignedWord) (v : Fin W.size × Bool) :
    W.endNumber (W.gauss.inEnd v) = 2 * W.position v := by
  obtain ⟨a, b⟩ := v
  cases b <;> cases hs : W.signs[(a : ℕ)] <;>
    simp [endNumber, GaussDiagram.inEnd, hs]

/-- The number of an exit. -/
theorem endNumber_outEnd (W : SignedWord) (v : Fin W.size × Bool) :
    W.endNumber (W.gauss.outEnd v) = 2 * W.position v + 1 := by
  obtain ⟨a, b⟩ := v
  cases b <;> cases hs : W.signs[(a : ℕ)] <;>
    simp [endNumber, GaussDiagram.outEnd, hs]

/-- Different darts have different numbers. -/
theorem Valid.endNumber_injective (h : W.Valid) : Function.Injective W.endNumber := by
  intro x y he
  rcases W.gauss.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
    rcases W.gauss.eq_inEnd_or_outEnd y with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    simp only [endNumber_inEnd, endNumber_outEnd] at he <;>
    first | omega | rw [h.position_injective (by omega : W.position v = W.position w)]

/-- There are four darts at every crossing. -/
theorem Valid.endNumber_lt (h : W.Valid) (x : Fin W.size × Fin 4) :
    W.endNumber x < 4 * W.size := by
  rcases W.gauss.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
    simp only [endNumber_inEnd, endNumber_outEnd] <;> have := h.position_lt v <;> omega

/-- The next dart counterclockwise, on the numbers. -/
theorem Valid.endNumber_turn (h : W.Valid) (x : Fin W.size × Fin 4) :
    W.endNumber (x.1, x.2 + 1) = shadowTurn W.pairing W.senses (W.endNumber x) := by
  obtain ⟨a, s⟩ := x
  have hp := fun b => h.getD_pairing a b
  have ht := fun b => h.getD_senses a b
  simp only [Fin.getElem_fin, List.getD_eq_getElem?_getD] at hp ht
  have hne : W.position (a, true) ≠ W.position (a, false) := fun he => by
    simpa using h.position_injective he
  have d0 : ∀ k : ℕ, 2 * k / 2 = k := by omega
  have d1 : ∀ k : ℕ, (2 * k + 1) / 2 = k := by omega
  simp only [endNumber, shadowTurn]
  fin_cases s <;> rcases Bool.eq_false_or_eq_true W.signs[(a : ℕ)] with hs | hs <;>
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
    simp [d0, d1, hp, ht, hs, hlt, hlt.not_gt]

/-- The other end of an arc, on the numbers. -/
theorem Valid.endNumber_edge (h : W.Valid) (x : Fin W.size × Fin 4) :
    W.endNumber (W.diagram.edge x) = shadowArc (2 * W.size) (W.endNumber x) := by
  show W.endNumber (W.gauss.edgeFun x) = _
  rcases W.gauss.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [GaussDiagram.edgeFun_inEnd, endNumber_outEnd, endNumber_inEnd]
    have hn := h.position_next (W.gauss.next.symm v)
    rw [Equiv.apply_symm_apply] at hn
    have := h.position_lt (W.gauss.next.symm v)
    rw [shadowArc, if_pos (by omega), hn]
    rcases Nat.lt_or_ge (W.position (W.gauss.next.symm v) + 1) (2 * W.size) with hl | hl
    · rw [Nat.mod_eq_of_lt hl,
        show 2 * (W.position (W.gauss.next.symm v) + 1) + 2 * (2 * W.size) - 1 =
          2 * W.position (W.gauss.next.symm v) + 1 + 2 * (2 * W.size) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show W.position (W.gauss.next.symm v) + 1 = 2 * W.size by omega, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega)]
      all_goals omega
  · rw [GaussDiagram.edgeFun_outEnd, endNumber_inEnd, endNumber_outEnd, h.position_next]
    rw [shadowArc, if_neg (by omega),
      show 2 * W.position v + 1 + 1 = 2 * (W.position v + 1) by omega,
      Nat.mul_mod_mul_left]

/-- A step round a face, on the numbers. -/
theorem Valid.endNumber_faceStep (h : W.Valid) (x : Fin W.size × Fin 4) :
    W.endNumber (W.diagram.turn (W.diagram.edge x)) =
      faceStep W.pairing W.senses (W.endNumber x) := by
  refine (h.endNumber_turn (W.diagram.edge x)).trans ?_
  rw [faceStep, show W.pairing.length = 2 * W.size by simp [pairing, h.length_word],
    h.endNumber_edge]

/-- The faces of the diagram, counted on the numbers. -/
theorem Valid.numFaces_diagram (h : W.Valid) :
    W.diagram.numFaces = shadowFaces W.pairing W.senses := by
  rw [W.diagram.toUnorientedDiagram.numFaces_eq_faceCount, _root_.Diagram.faceCount, shadowFaces,
    show 2 * W.pairing.length = 4 * W.size by simp [pairing, h.length_word]; omega]
  refine numCycles_eq_countP (α := Fin W.size × ZMod 4) _ (r := fun x => W.endNumber x)
    (faceStep W.pairing W.senses) h.endNumber_injective h.endNumber_lt
    (by simp [Fintype.card_prod, ZMod.card, Nat.mul_comm]) fun x => ?_
  exact h.endNumber_faceStep x

/-- The diagram of a word with crossings has one piece. -/
theorem Valid.numClassesUnder_diagram (h : W.Valid) (hn : 0 < W.size) :
    numClassesUnder W.diagram.edge W.diagram.turn = 1 := by
  have hturn : Function.Injective W.diagram.turn := fun a b hab => by
    simpa [UnorientedDiagram.turn, Prod.ext_iff] using hab
  rw [numClassesUnder_eq_card_quotient W.diagram.edge.injective hturn]
  let S := generatedSetoid (⇑W.diagram.edge) W.diagram.turn
  have hs : ∀ (a : Fin W.size) (s : Fin 4), S (a, 0) (a, s) := by
    intro a s
    have h1 : ∀ s : Fin 4, S (a, s) (a, s + 1) := fun s => .rel _ _ (Or.inr rfl)
    fin_cases s
    exacts [.refl _, h1 0, .trans _ _ _ (h1 0) (h1 1),
      .trans _ _ _ (.trans _ _ _ (h1 0) (h1 1)) (h1 2)]
  have hnext : ∀ v, S ((v : Fin W.size × Bool).1, 0) ((W.gauss.next v).1, 0) := fun v =>
    .trans _ _ _ (.trans _ _ _ (hs _ (W.gauss.outEnd v).2)
      (.rel _ _ (Or.inl (W.gauss.edgeFun_outEnd v)))) (.symm _ _ (hs _ _))
  obtain ⟨v₀, hv₀⟩ := h.exists_position_eq (k := 0) (by omega)
  have hall : ∀ k v, W.position v = k → S (v₀.1, 0) (v.1, 0) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [h.position_injective (hv.trans hv₀.symm)]
    | succ k ih =>
      intro v hv
      have hlt := h.position_lt v
      obtain ⟨u, hu⟩ := h.exists_position_eq (k := k) (by omega)
      have : W.gauss.next u = v := h.position_injective (by
        rw [h.position_next, hu, hv, Nat.mod_eq_of_lt (by omega)])
      exact this ▸ .trans _ _ _ (ih u hu) (hnext u)
  have : Subsingleton (Quotient S) := ⟨fun p q => by
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rename_i x y
    exact Quotient.sound (.trans _ _ _
      (.symm _ _ (.trans _ _ _ (hall _ (x.1, false) rfl) (hs _ _)))
      (.trans _ _ _ (hall _ (y.1, false) rfl) (hs _ _)))⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨Quotient.mk S (⟨0, hn⟩, 0)⟩⟩

/-- **A word with crossings has a planar diagram exactly when Euler's count holds for its
shadow.** -/
theorem isPlanar_diagram_iff (h : W.Valid) (hn : 0 < W.size) :
    W.diagram.IsPlanar ↔ IsPlanarShadow W.pairing W.senses := by
  rw [UnorientedDiagram.IsPlanar, h.numClassesUnder_diagram hn, h.numFaces_diagram,
    IsPlanarShadow, show W.pairing.length = 2 * W.size by simp [pairing, h.length_word],
    show W.diagram.numCrossings = W.size from rfl]
  omega

/-- A word checked to be planar has a planar diagram. -/
theorem IsPlanarWord.isPlanar_diagram (h : W.IsPlanarWord) : W.diagram.IsPlanar := by
  rcases h.2 with h0 | hs
  · have : IsEmpty (Fin W.diagram.numCrossings) := by
      rw [show W.diagram.numCrossings = W.size from rfl, h0]; infer_instance
    simp [UnorientedDiagram.IsPlanar, UnorientedDiagram.numFaces, numClassesUnder,
      show W.diagram.numCrossings = 0 from h0, Finset.univ_eq_empty]
  · rcases Nat.eq_zero_or_pos W.size with h0 | hn
    · simp [IsPlanarShadow, shadowFaces, pairing,
        List.eq_nil_of_length_eq_zero (by simpa [h0] using h.1.length_word)] at hs
    · exact (isPlanar_diagram_iff h.1 hn).2 hs

end VolumeConjecture.Expansion.SignedWord
