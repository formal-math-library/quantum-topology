import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Transfer

/-!
# Full twists and doubled kinks

Two antiparallel strands with a full twist and the double of a strand with a kink differ by two
first moves and one third move.  The moves are carried out on signed Gauss words, anywhere in a
word; the coloured Jones polynomials are those of the codes, planar or not.

## Main results

* `KashaevVolumeConjecture.TwistKnots.coloredJones_insert_kink`: a kink may be put in anywhere.
* `KashaevVolumeConjecture.TwistKnots.coloredJones_fullTwist`: a full twist is a doubled kink.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace KashaevVolumeConjecture.TwistKnots

/-- The entry of a signed Gauss word for a visit of the crossing `c`, the upper one for `true`. -/
def entry (c : ℕ) (b : Bool) : ℕ := 2 * c + b.toNat

/-- Half of an entry is the number of its crossing. -/
theorem entry_div_two (c : ℕ) (b : Bool) : entry c b / 2 = c := by
  cases b <;> simp [entry]
  omega

variable {W : SignedWord}

/-- In a word without repeats the entry after `x` is the one written next to it. -/
theorem nextVisit_of_eq_append {l₁ l₂ : List ℕ} {x y : ℕ} (hw : W.word.Nodup)
    (h : W.word = l₁ ++ x :: y :: l₂) : W.nextVisit x = y := by
  have hx : x ∉ l₁ := by
    rw [h, List.nodup_append] at hw
    exact fun hx => hw.2.2 _ hx _ List.mem_cons_self rfl
  have hi : W.word.idxOf x = l₁.length := by
    rw [h, List.idxOf_append_of_notMem hx]
    simp
  have hlen : W.word.length = l₁.length + (l₂.length + 2) := by simp [h]
  rw [nextVisit, hi, Nat.mod_eq_of_lt (by omega)]
  simp [h]

/-- The diagram of a valid word is that of a knot. -/
theorem isKnotDiagram (h : W.Valid) : W.diagram.IsKnotDiagram :=
  (W.diagram.numCircles_gaussDiagram.symm.trans (by rw [gaussDiagram_diagram])).trans
    h.numCircles_gauss

/-- Taking away the last crossing does not change the names of the others. -/
theorem erase_last {w : List ℕ} {s : List Bool} {ε : Bool} :
    (⟨w, s ++ [ε]⟩ : SignedWord).erase [s.length] =
      ⟨w.filter fun x => decide (x / 2 < s.length), s⟩ := by
  have hs : (⟨w, s ++ [ε]⟩ : SignedWord).survivors [s.length] = List.range s.length := by
    have : (⟨w, s ++ [ε]⟩ : SignedWord).size = s.length + 1 := by simp [size]
    rw [survivors, this, List.range_succ, List.filter_append, List.filter_eq_self.2 fun x hx => ?_]
    · simp
    · simpa using (List.mem_range.1 hx).ne
  rw [erase, hs, renumber]
  congr 1
  · have : ∀ x, (List.range s.length).contains (x / 2) = decide (x / 2 < s.length) := fun x => by
      simp
    simp only [this]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    have hx' : x / 2 < s.length := by simpa using (List.mem_filter.1 hx).2
    have : (List.range s.length).idxOf (x / 2) = x / 2 := by
      have := (List.nodup_range (n := s.length)).idxOf_getElem (x / 2) (by simpa using hx')
      simpa using this
    rw [this, id]
    omega
  · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have : i < s.length := by simpa using h₁
    simp [List.getElem?_append_left this, this]

/-- **A kink may be put in anywhere.** The new crossing gets the last number. -/
theorem coloredJones_insert_kink {w₁ w₂ : List ℕ} {s : List Bool}
    (h : (⟨w₁ ++ w₂, s⟩ : SignedWord).Valid) (b ε : Bool) :
    (⟨w₁ ++ entry s.length b :: entry s.length (!b) :: w₂, s ++ [ε]⟩ : SignedWord).Valid ∧
    ∀ n : ℤ, (⟨w₁ ++ entry s.length b :: entry s.length (!b) :: w₂,
        s ++ [ε]⟩ : SignedWord).diagram.coloredJones n =
      (⟨w₁ ++ w₂, s⟩ : SignedWord).diagram.coloredJones n := by
  set V : SignedWord := ⟨w₁ ++ entry s.length b :: entry s.length (!b) :: w₂, s ++ [ε]⟩ with hVdef
  have hV : V.Valid := by
    have h1 : (w₁ ++ entry s.length b :: entry s.length (!b) :: w₂).Perm
        (entry s.length b :: entry s.length (!b) :: (w₁ ++ w₂)) := by
      refine (List.perm_middle).trans (List.Perm.cons _ List.perm_middle)
    refine h1.trans (((h.cons _).cons _).trans ?_)
    have h2 : List.range (2 * V.size) = List.range (2 * s.length) ++
        [2 * s.length, 2 * s.length + 1] := by
      have : 2 * V.size = 2 * s.length + 1 + 1 := by simp [V, size]; ring
      rw [this, List.range_succ, List.range_succ, List.append_assoc]
      rfl
    rw [h2]
    refine List.Perm.trans ?_ List.perm_append_comm
    cases b
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
  have he : V.erase [s.length] = ⟨w₁ ++ w₂, s⟩ := by
    rw [hVdef, erase_last]
    congr 1
    have hf : ∀ l : List ℕ, (∀ x ∈ l, x ∈ w₁ ++ w₂) →
        l.filter (fun x => decide (x / 2 < s.length)) = l := fun l hl =>
      List.filter_eq_self.2 fun x hx => by
        have := (h.mem_word_iff).1 (hl x hx)
        have h3 : x < 2 * s.length := this
        simpa using (by omega : x / 2 < s.length)
    rw [List.filter_append, hf w₁ fun x hx => List.mem_append_left _ hx,
      List.filter_cons_of_neg (by simp [entry_div_two]),
      List.filter_cons_of_neg (by simp [entry_div_two]),
      hf w₂ fun x hx => List.mem_append_right _ hx]
  have hloop : V.isLoopAt s.length := by
    have hn := nextVisit_of_eq_append (W := V) hV.nodup rfl
    have hlt : s.length < V.size := by simp [V, size]
    simp only [isLoopAt, adjacentVisits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq]
    refine ⟨hlt, ?_⟩
    cases b
    · exact Or.inl (by simpa [entry] using hn)
    · exact Or.inr (by simpa [entry] using hn)
  refine ⟨hV, fun n => ?_⟩
  have hm := isFirstMove_of_isLoopAt hV hloop (he ▸ h)
  rw [he, ← gaussDiagram_diagram, ← gaussDiagram_diagram] at hm
  exact (Canon.LinkDiagram.isReidemeisterOne_of_gaussDiagram hm).coloredJones_eq
    (isKnotDiagram hV) n

/-- Two entries of a word with the same successor are equal. -/
theorem nextVisit_inj (h : W.Valid) {x y : ℕ} (hx : x ∈ W.word) (hy : y ∈ W.word)
    (e : W.nextVisit x = W.nextVisit y) : x = y := by
  rw [h.nextVisit_eq hx, h.nextVisit_eq hy] at e
  exact W.word.formPerm.injective e

/-- **The slide in a full twist with a kink on one strand.** -/
theorem coloredJones_slide {P Q R : List ℕ} {s : List Bool} {c a d : ℕ} {t : Bool}
    (h : (⟨P ++ entry c t :: entry a (!t) ::
      (Q ++ entry a t :: entry d t :: entry d (!t) :: entry c (!t) :: R), s⟩ : SignedWord).Valid)
    (hc : s.getD c false = !t) (ha : s.getD a false = !t) (hd : s.getD d false = t) :
    (⟨P ++ entry a (!t) :: entry c t ::
      (Q ++ entry d t :: entry a t :: entry c (!t) :: entry d (!t) :: R), s⟩ : SignedWord).Valid ∧
    ∀ n : ℤ, (⟨P ++ entry a (!t) :: entry c t ::
      (Q ++ entry d t :: entry a t :: entry c (!t) :: entry d (!t) :: R),
        s⟩ : SignedWord).diagram.coloredJones n =
      (⟨P ++ entry c t :: entry a (!t) ::
      (Q ++ entry a t :: entry d t :: entry d (!t) :: entry c (!t) :: R),
        s⟩ : SignedWord).diagram.coloredJones n := by
  set W : SignedWord := ⟨P ++ entry c t :: entry a (!t) ::
      (Q ++ entry a t :: entry d t :: entry d (!t) :: entry c (!t) :: R), s⟩ with hW
  set V : SignedWord := ⟨P ++ entry a (!t) :: entry c t ::
      (Q ++ entry d t :: entry a t :: entry c (!t) :: entry d (!t) :: R), s⟩ with hVdef
  have hV : V.Valid := by
    refine List.Perm.trans ?_ h
    refine List.Perm.append_left _ ((List.Perm.swap _ _ _).trans
      (((List.Perm.append_left _ ?_).cons _).cons _))
    exact (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _)
  -- the six entries of the triangle and the others
  have hE : ([entry c t, entry a (!t), entry a t, entry d t, entry d (!t), entry c (!t)] ++
      (P ++ Q ++ R)).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 h.nodup
    refine List.perm_middle.trans (List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ ?_)))
    rw [← List.append_assoc]
    refine List.perm_middle.trans (List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _
      (List.perm_middle.trans (List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ ?_)))))))
    exact List.Perm.refl _
  obtain ⟨hE1, -, hE2⟩ := List.nodup_append.1 hE
  have hca : c ≠ a := by
    rintro rfl
    cases t <;> simp [entry] at hE1
  have had : a ≠ d := by
    rintro rfl
    cases t <;> simp [entry] at hE1
  have hcd : c ≠ d := by
    rintro rfl
    cases t <;> simp [entry] at hE1
  have hmem : ∀ b : Bool, entry c b ∈ W.word ∧ entry a b ∈ W.word ∧ entry d b ∈ W.word :=
    fun b => by
      rw [hW]
      cases t <;> cases b <;> simp
  have hlt : ∀ e, entry e false ∈ W.word → e < W.size := fun e he => by
    have := h.mem_word_iff.1 he
    simp only [entry, Bool.toNat_false] at this
    omega
  have hslid : W.slid (if t then a else c) d (if t then c else a) = V := by
    have hfix : ∀ l : List ℕ, (∀ x ∈ l, x ∈ P ++ Q ++ R) →
        l.map (slideVisit (if t then a else c) d (if t then c else a)) = l := fun l hl => by
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      have hx' := fun y hy => hE2 y hy x (hl x hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx'
      cases t <;> simp only [entry, Bool.toNat_false, Bool.toNat_true, add_zero, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, if_false, if_true] at h1 h2 h3 h4 h5 h6 ⊢ <;>
        simp [slideVisit, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
    rw [slid, hW, hVdef]
    congr 1
    simp only [List.map_append, List.map_cons]
    rw [hfix P fun x hx => by simp [hx], hfix Q fun x hx => by simp [hx],
      hfix R fun x hx => by simp [hx]]
    cases t <;> simp [entry, slideVisit] <;> (repeat' split) <;> omega
  have n₁ : W.nextVisit (entry c t) = entry a (!t) := nextVisit_of_eq_append h.nodup rfl
  have n₂ : W.nextVisit (entry a t) = entry d t :=
    nextVisit_of_eq_append (l₁ := P ++ entry c t :: entry a (!t) :: Q)
      (l₂ := entry d (!t) :: entry c (!t) :: R) h.nodup (by simp [hW])
  have n₃ : W.nextVisit (entry d t) = entry d (!t) :=
    nextVisit_of_eq_append (l₁ := P ++ entry c t :: entry a (!t) :: (Q ++ [entry a t]))
      (l₂ := entry c (!t) :: R) h.nodup (by simp [hW])
  have n₄ : W.nextVisit (entry d (!t)) = entry c (!t) :=
    nextVisit_of_eq_append
      (l₁ := P ++ entry c t :: entry a (!t) :: (Q ++ [entry a t, entry d t])) (l₂ := R) h.nodup
      (by simp [hW])
  have n₅ : W.nextVisit (entry a (!t)) ≠ entry c t := by
    rcases hQ : Q with _ | ⟨q, Q'⟩
    · rw [nextVisit_of_eq_append (l₁ := P ++ [entry c t]) (y := entry a t)
        (l₂ := entry d t :: entry d (!t) :: entry c (!t) :: R) h.nodup (by simp [hW, hQ])]
      intro e
      have := congrArg (· / 2) e
      simp only [entry_div_two] at this
      exact hca this.symm
    · rw [nextVisit_of_eq_append (l₁ := P ++ [entry c t]) (y := q)
        (l₂ := Q' ++ entry a t :: entry d t :: entry d (!t) :: entry c (!t) :: R) h.nodup
        (by simp [hW, hQ])]
      exact fun e => hE2 _ List.mem_cons_self q (by simp [hQ]) e.symm
  have htri : W.isTriangleAt (if t then a else c) d (if t then c else a) := by
    have hc' := hlt c (hmem false).1
    have ha' := hlt a (hmem false).2.1
    have hd' := hlt d (hmem false).2.2
    have sc : W.signs.getD c false = !t := hc
    have sa : W.signs.getD a false = !t := ha
    have sd : W.signs.getD d false = t := hd
    cases t
    · have n₆ : W.nextVisit (entry c true) ≠ entry d true := fun e => by
        have := congrArg (· / 2) (nextVisit_inj h (hmem true).1 (hmem false).2.2 (e.trans n₃.symm))
        simp only [entry_div_two] at this
        exact hcd this
      simp only [entry, Bool.toNat_false, Bool.toNat_true, add_zero, Bool.not_false]
        at n₁ n₂ n₃ n₄ n₆
      have n₇ : (2 * d + 1 == 2 * a) = false := by simp; omega
      simp only [isTriangleAt, n₁, n₂, n₃, n₄, n₇, sc, sa, sd, Bool.false_eq_true, if_false,
        beq_eq_false_iff_ne.2 n₆, hc', ha', hd', ne_eq, hca, had.symm, hcd]
      simp
    · simp only [entry, Bool.toNat_false, Bool.toNat_true, add_zero, Bool.not_true]
        at n₁ n₂ n₃ n₄ n₅
      simp only [isTriangleAt, n₁, n₂, n₃, n₄, sc, sa, sd, if_true,
        beq_eq_false_iff_ne.2 n₅, hc', ha', hd', ne_eq, hca.symm, had, hcd.symm]
      simp
  refine ⟨hV, fun n => ?_⟩
  have hm := isThirdMove_of_isTriangleAt h htri (hslid ▸ hV)
  rw [hslid, ← gaussDiagram_diagram, ← gaussDiagram_diagram] at hm
  exact ((Canon.LinkDiagram.isReidemeisterThree_of_gaussDiagram hm).coloredJones_eq
    (isKnotDiagram h) n).symm

/-- **A full twist of two antiparallel strands is a doubled kink.** The two crossings `c`, `a` of
the twist become the crossings of the two strands in the doubled kink; the strands cross
themselves at the two new crossings. -/
theorem coloredJones_fullTwist {P Q R : List ℕ} {s : List Bool} {c a : ℕ} {t : Bool}
    (h : (⟨P ++ entry c t :: entry a (!t) :: (Q ++ entry a t :: entry c (!t) :: R),
      s⟩ : SignedWord).Valid)
    (hc : s.getD c false = !t) (ha : s.getD a false = !t) :
    (⟨P ++ entry a (!t) :: entry (s.length + 1) (!t) :: entry (s.length + 1) t :: entry c t ::
      (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R),
        s ++ [t, t]⟩ : SignedWord).Valid ∧
    ∀ n : ℤ, (⟨P ++ entry a (!t) :: entry (s.length + 1) (!t) :: entry (s.length + 1) t ::
      entry c t :: (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R),
        s ++ [t, t]⟩ : SignedWord).diagram.coloredJones n =
      (⟨P ++ entry c t :: entry a (!t) :: (Q ++ entry a t :: entry c (!t) :: R),
        s⟩ : SignedWord).diagram.coloredJones n := by
  have hlt : ∀ e b, entry e b ∈ P ++ entry c t :: entry a (!t) ::
      (Q ++ entry a t :: entry c (!t) :: R) → e < s.length := fun e b he => by
    have h1 : entry e b < 2 * s.length := h.mem_word_iff.1 he
    have := entry_div_two e b
    omega
  have hc' : c < s.length := hlt c t (by simp)
  have ha' : a < s.length := hlt a t (by simp)
  -- the kink on the outer strand
  have e₁ : P ++ entry c t :: entry a (!t) :: (Q ++ entry a t :: entry c (!t) :: R) =
      (P ++ entry c t :: entry a (!t) :: (Q ++ [entry a t])) ++ entry c (!t) :: R := by simp
  have e₂ : (P ++ entry c t :: entry a (!t) :: (Q ++ [entry a t])) ++
      entry s.length t :: entry s.length (!t) :: entry c (!t) :: R =
      P ++ entry c t :: entry a (!t) ::
        (Q ++ entry a t :: entry s.length t :: entry s.length (!t) :: entry c (!t) :: R) := by simp
  rw [e₁] at h
  obtain ⟨h₁, j₁⟩ := coloredJones_insert_kink h t t
  rw [e₂] at h₁ j₁
  rw [← e₁] at j₁
  -- the slide
  obtain ⟨h₂, j₂⟩ := coloredJones_slide h₁ (by simpa [List.getElem?_append_left hc'] using hc)
    (by simpa [List.getElem?_append_left ha'] using ha) (by simp)
  -- the kink on the inner strand
  have e₃ : P ++ entry a (!t) :: entry c t ::
      (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R) =
      (P ++ [entry a (!t)]) ++ entry c t ::
      (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R) := by simp
  rw [e₃] at h₂ j₂
  obtain ⟨h₃, j₃⟩ := coloredJones_insert_kink h₂ (!t) t
  have hl : (s ++ [t]).length = s.length + 1 := by simp
  rw [hl, Bool.not_not] at h₃ j₃
  have e₄ : (P ++ [entry a (!t)]) ++ entry (s.length + 1) (!t) :: entry (s.length + 1) t ::
      entry c t ::
        (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R) =
      P ++ entry a (!t) :: entry (s.length + 1) (!t) :: entry (s.length + 1) t :: entry c t ::
      (Q ++ entry s.length t :: entry a t :: entry c (!t) :: entry s.length (!t) :: R) := by simp
  have e₅ : s ++ [t] ++ [t] = s ++ [t, t] := by simp
  rw [e₄, e₅] at h₃ j₃
  exact ⟨h₃, fun n => (j₃ n).trans ((j₂ n).trans (j₁ n))⟩

end KashaevVolumeConjecture.TwistKnots
