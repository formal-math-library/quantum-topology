import Canon.Published.GaussDiagram.GaussWord
import Canon.GaussDiagram.Based.Sanity
import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.WKnot.Word
import Canon.WKnot.GaussDiagram

/-!
# Tests for Gauss words

Words of knot diagrams from the literature are Gauss words, and words in which a name is used
wrongly are not. The word of a based Gauss diagram is a Gauss word without chords, it determines
the diagram, and every such word arises in this way, up to the names of the arrows. Descending
words are told from others on examples, with and without chords.
-/

namespace Published.GaussDiagram.GaussWordSanity

open Letter

/-- The letter with a new name. -/
def rename {ι κ : Type*} (f : ι → κ) : Letter ι → Letter κ
  | tail a s => tail (f a) s
  | head a s => head (f a) s
  | chordEnd a s => chordEnd (f a) s

/-- The sign of a letter. -/
def sign {ι : Type*} : Letter ι → ℤˣ
  | tail _ s | head _ s | chordEnd _ s => s

/-! ### Gauss words -/

/-- There are six letters with a given name: three kinds, each with the two signs. -/
theorem letter_eq (p : Letter Unit) :
    p = tail () 1 ∨ p = tail () (-1) ∨ p = head () 1 ∨ p = head () (-1) ∨
      p = chordEnd () 1 ∨ p = chordEnd () (-1) := by
  obtain ⟨_, s⟩ | ⟨_, s⟩ | ⟨_, s⟩ := p <;> obtain rfl | rfl := Int.units_eq_one_or s <;> simp

/-- The code `O1+ U2+ O3+ U1+ O2+ U3+` of the trefoil is a Gauss word. -/
theorem isGaussWord_trefoil :
    IsGaussWord [tail 1 1, head 2 1, tail 3 1, head 1 1, tail 2 1, head 3 1] := by decide

/-- The code `O1- O2- U1- O3+ U2- O4+ U3+ U4+` of the virtual knot `4.12` is a Gauss word. -/
theorem isGaussWord_virtual_four_twelve :
    IsGaussWord [tail 1 (-1), tail 2 (-1), head 1 (-1), tail 3 1, head 2 (-1), tail 4 1,
      head 3 1, head 4 1] := by decide

/-- A word with one arrow and one chord. -/
theorem isGaussWord_arrow_chord :
    IsGaussWord [chordEnd 0 (-1), tail 1 1, chordEnd 0 (-1), head 1 1] := by decide

/-- The word of the empty diagram is a Gauss word. -/
theorem isGaussWord_nil : IsGaussWord ([] : List (Letter ℕ)) := by decide

/-- A crossing that is passed once gives no Gauss word, and neither does a crossing that is passed
three times. -/
theorem not_isGaussWord_once_thrice :
    ¬ IsGaussWord [tail 1 1] ∧ ¬ IsGaussWord [tail 1 1, head 1 1, tail 1 1] := by decide

/-- A crossing that is passed over both times gives no Gauss word. -/
theorem not_isGaussWord_over_over : ¬ IsGaussWord [tail 1 1, tail 1 1] := by decide

/-- The two passages through a crossing have the same sign. -/
theorem not_isGaussWord_signs : ¬ IsGaussWord [tail 1 1, head 1 (-1)] := by decide

/-- An arrow and a chord have different names. -/
theorem not_isGaussWord_over_chord : ¬ IsGaussWord [tail 1 1, chordEnd 1 1] := by decide

section General

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Whether a word is a Gauss word does not depend on the order of its letters. -/
theorem isGaussWord_of_perm {w w' : List (Letter ι)} (h : w.Perm w') (hw : IsGaussWord w) :
    IsGaussWord w' :=
  fun p hp => (h.symm.filter _).trans (hw p (h.symm.mem_iff.1 hp))

/-- The arrows and chords may be renamed. -/
theorem isGaussWord_map_iff (f : ι → κ) (hf : Function.Injective f) (w : List (Letter ι)) :
    IsGaussWord (w.map (rename f)) ↔ IsGaussWord w := by
  have hinj : Function.Injective (rename f) := by
    rintro (⟨i, s⟩ | ⟨i, s⟩ | ⟨i, s⟩) (⟨j, t⟩ | ⟨j, t⟩ | ⟨j, t⟩) h <;>
      simp_all [rename, hf.eq_iff]
  have hname : ∀ p, (rename f p).name = f p.name := by rintro (_ | _ | _) <;> rfl
  have hopp : ∀ p, (rename f p).opposite = rename f p.opposite := by rintro (_ | _ | _) <;> rfl
  simp only [IsGaussWord, List.forall_mem_map, List.filter_map, Function.comp_def, hname, hopp,
    hf.eq_iff]
  refine forall₂_congr fun p _ => ?_
  exact List.map_perm_map_iff hinj (l' := [p, p.opposite])

/-- Every letter of a Gauss word is accompanied by the letter at the other end. -/
theorem opposite_mem {w : List (Letter ι)} (hw : IsGaussWord w) {p : Letter ι} (hp : p ∈ w) :
    p.opposite ∈ w :=
  (List.mem_filter.1 ((hw p hp).symm.subset (by simp))).1

/-- A Gauss word has twice as many letters as arrows and chords. -/
theorem length_eq {w : List (Letter ι)} (hw : IsGaussWord w) :
    w.length = 2 * (w.map Letter.name).toFinset.card := by
  have h : ∀ a ∈ (w.map Letter.name).toFinset, (w.filter fun q => q.name = a).length = 2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact (hw p hp).length_eq
  rw [mul_comm, ← Finset.sum_const_nat h, ← List.length_map (as := w) Letter.name,
    ← List.sum_toFinset_count_eq_length (w.map Letter.name)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  congr 1

/-- In a Gauss word every position `i` has exactly one other position `j` with the same name, and
the letter there is the letter at the other end of the arrow or chord. -/
theorem exists_partner {w : List (Letter ι)} (hw : IsGaussWord w) (i : Fin w.length) :
    ∃ j, j ≠ i ∧ w[j] = w[i].opposite ∧
      ∀ k : Fin w.length, w[k].name = w[i].name ↔ k = i ∨ k = j := by
  have hperm := hw w[i] (List.getElem_mem i.isLt)
  set l := (List.finRange w.length).filter fun k => w[k].name = w[i].name with hl
  have hmap : ∀ P : Letter ι → Bool,
      w.filter P = ((List.finRange w.length).filter fun k => P w[k]).map fun k => w[k] := by
    intro P
    conv_lhs => rw [← List.ofFn_getElem (xs := w), List.ofFn_eq_map, List.filter_map]
    rfl
  rw [hmap, ← hl] at hperm
  have hnodup : l.Nodup := (List.nodup_finRange _).filter _
  have hmem : ∀ k, k ∈ l ↔ w[k].name = w[i].name := fun k => by simp [hl]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (by simpa using hperm.length_eq : l.length = 2)
  rw [hab] at hnodup hmem hperm
  have hne : a ≠ b := by simpa using hnodup
  have hi := (hmem i).2 rfl
  simp only [List.map_cons, List.map_nil] at hperm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hmem
  obtain rfl | rfl := hi
  · refine ⟨b, hne.symm, ?_, fun k => (hmem k).symm⟩
    simpa using hperm.cons_inv
  · refine ⟨a, hne, ?_, fun k => (hmem k).symm.trans or_comm⟩
    simpa using ((List.Perm.swap _ _ _).trans hperm).cons_inv

end General

/-! ### The word of a based Gauss diagram -/

/-- The word of the based Gauss diagram of the trefoil. -/
theorem gaussWord_trefoil :
    gaussWord BasedGaussDiagram.Tests.trefoil =
      [tail 3 1, head 1 1, tail 5 1, head 3 1, tail 1 1, head 5 1] := by decide

/-- The word of a based Gauss diagram is a Gauss word. -/
theorem isGaussWord_gaussWord (D : BasedGaussDiagram) : IsGaussWord (gaussWord D) := by
  intro p hp
  set L : Fin (2 * D.arrows) → Letter ℕ := fun i =>
    if D.isHead i then head i (D.sign i) else tail (D.partner i) (D.sign i) with hL
  have hw : gaussWord D = (List.finRange _).map L := List.ofFn_eq_map
  rw [hw] at hp ⊢
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  have hopp : L (D.partner i) = (L i).opposite := by
    simp only [hL, D.isHead_partner, D.partner_partner, D.sign_partner]
    cases D.isHead i <;> rfl
  have hname : ∀ j, (L j).name = (L i).name ↔ j = i ∨ j = D.partner i := by
    intro j
    have hj : (L j).name = if D.isHead j then (j : ℕ) else D.partner j := by
      simp only [hL]; split <;> rfl
    have hi : (L i).name = if D.isHead i then (i : ℕ) else D.partner i := by
      simp only [hL]; split <;> rfl
    rw [hj, hi]
    constructor
    · intro h
      split at h <;> split at h <;> rename_i h1 h2
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
      · exact Or.inr (by rw [← Fin.ext h, D.partner_partner])
      · exact Or.inl (by rw [← D.partner_partner j, Fin.ext h, D.partner_partner])
    · rintro (rfl | rfl)
      · rfl
      · rw [D.isHead_partner, D.partner_partner]
        cases D.isHead i <;> rfl
  rw [← hopp, List.filter_map]
  refine List.Perm.map L (l₂ := [i, D.partner i]) ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ?_).2 fun j => ?_
  · simpa using (BasedGaussDiagram.Tests.partner_ne D i).symm
  · simp [hname]

/-- A based Gauss diagram is determined by its word. -/
theorem gaussWord_injective : Function.Injective gaussWord := by
  rintro ⟨n, p, b, s, hp, hb, hs⟩ ⟨n', p', b', s', hp', hb', hs'⟩ h
  have hn : n = n' := by simpa [gaussWord] using congrArg List.length h
  subst hn
  have h1 := List.ofFn_injective h
  have h2 : ∀ i, b i = b' i ∧ s i = s' i := by
    intro i
    have := congrFun h1 i
    cases hi : b i <;> cases hi' : b' i <;> simp_all
  have hbb : b = b' := funext fun i => (h2 i).1
  have hss : s = s' := funext fun i => (h2 i).2
  subst hbb hss
  have h3 : ∀ i, b i = false → p i = p' i := by
    intro i hi
    have := congrFun h1 i
    simpa [hi, Fin.ext_iff] using this
  have h4 : p = p' := by
    funext i
    cases hi : b i
    · exact h3 i hi
    · have h5 := h3 (p i) (by rw [hb, hi]; rfl)
      rw [hp] at h5
      exact ((congrArg p' h5).trans (hp' (p i))).symm
  subst h4
  rfl

/-- Every Gauss word without chords is the word of a based Gauss diagram, up to the names of the
arrows. -/
theorem exists_map_eq_gaussWord {ι : Type*} [DecidableEq ι] (w : List (Letter ι))
    (hw : IsGaussWord w) (hc : ∀ p ∈ w, ¬ p.isChordEnd) :
    ∃ (D : BasedGaussDiagram) (f : ι → ℕ), Set.InjOn f {a | ∃ p ∈ w, p.name = a} ∧
      w.map (rename f) = gaussWord D := by
  classical
  choose q hq1 hq2 hq3 using exists_partner hw
  have hc' : ∀ i : Fin w.length, ¬ w[i].isChordEnd := fun i => hc _ (List.getElem_mem i.isLt)
  have hopp : ∀ p : Letter ι, ¬ p.isChordEnd → p.opposite.name = p.name ∧
      sign p.opposite = sign p ∧ p.opposite.isTail = !p.isTail := by
    rintro (_ | _ | _) h <;> simp_all [opposite, name, sign, isTail, isChordEnd]
  have hname : ∀ i, w[q i].name = w[i].name := fun i => by rw [hq2, (hopp _ (hc' i)).1]
  have hqq : ∀ i, q (q i) = i := fun i =>
    (((hq3 (q i) i).1 (hname i).symm).resolve_left (hq1 i).symm).symm
  have htail : ∀ i, w[q i].isTail = !w[i].isTail := fun i => by rw [hq2, (hopp _ (hc' i)).2.2]
  -- the renaming
  let f : ι → ℕ := fun a =>
    if h : ∃ i : Fin w.length, w[i].name = a ∧ w[i].isTail = false then h.choose else 0
  have hf : ∀ i : Fin w.length, w[i].isTail = false → f w[i].name = i := by
    intro i hi
    have h : ∃ j : Fin w.length, w[j].name = w[i].name ∧ w[j].isTail = false := ⟨i, rfl, hi⟩
    have h1 := h.choose_spec
    simp only [f, dif_pos h]
    obtain h2 | h2 := (hq3 i h.choose).1 h1.1
    · rw [h2]
    · rw [h2, htail, hi] at h1
      exact absurd h1.2 (by simp)
  have hf' : ∀ i : Fin w.length, w[i].isTail = true → f w[i].name = q i := fun i hi => by
    rw [← hname i, hf _ (by rw [htail, hi]; rfl)]
  obtain ⟨m, hm⟩ : ∃ m, w.length = 2 * m := ⟨_, length_eq hw⟩
  let e : Fin (2 * m) ≃ Fin w.length := finCongr hm.symm
  refine ⟨⟨m, fun i => e.symm (q (e i)), fun i => !w[e i].isTail, fun i => sign w[e i],
    fun i => by simp [hqq], fun i => ?_, fun i => ?_⟩, f, ?_, ?_⟩
  · change (!w[q (e i)].isTail) = !!w[e i].isTail
    rw [htail]
  · change sign w[q (e i)] = sign w[e i]
    rw [hq2, (hopp _ (hc' _)).2.1]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    obtain ⟨j, rfl⟩ := List.get_of_mem hb
    change f w[i].name = f w[j].name at hab
    change w[i].name = w[j].name
    cases hi : w[i].isTail <;> cases hj : w[j].isTail
    · rw [hf i hi, hf j hj] at hab
      rw [Fin.ext hab]
    · rw [hf i hi, hf' j hj] at hab
      rw [Fin.ext hab, hname]
    · rw [hf' i hi, hf j hj] at hab
      rw [← Fin.ext hab, hname]
    · rw [hf' i hi, hf' j hj] at hab
      have h := congrArg (fun k : Fin w.length => w[k].name) (Fin.ext hab)
      exact (hname i).symm.trans (h.trans (hname j))
  · refine List.ext_getElem (by simp [gaussWord, hm]) fun k hk hk' => ?_
    have hk1 : k < w.length := by simpa using hk
    have hi := hf ⟨k, hk1⟩
    have hi' := hf' ⟨k, hk1⟩
    have hck := hc' ⟨k, hk1⟩
    simp only [gaussWord, List.getElem_map, List.getElem_ofFn]
    change rename f w[k] = if (!w[k].isTail) = true then head k (sign w[k])
      else tail (q ⟨k, hk1⟩ : ℕ) (sign w[k])
    change w[k].isTail = false → f w[k].name = k at hi
    change w[k].isTail = true → f w[k].name = q ⟨k, hk1⟩ at hi'
    change ¬ w[k].isChordEnd at hck
    generalize w[k] = p at hi hi' hck
    obtain _ | _ | _ := p <;> simp_all [rename, isTail, isChordEnd, name, sign]

/-! ### The words of long w-knot diagrams -/

/-- The letter of a passage of a long w-knot diagram, whose word lists its crossings with their
signs, on the left for an over passage and on the right for an under passage. -/
def ofPassage : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → Letter ℕ :=
  Sum.elim (fun a => tail a.1 a.2) (fun a => head a.1 a.2)

/-- The word of a long w-knot diagram is a Gauss word. -/
theorem isGaussWord_wKnot (G : WKnot.LongGaussDiagram) : IsGaussWord (G.word.map ofPassage) := by
  obtain ⟨hr, hp⟩ := G.isGaussWord
  set T := WKnot.tails G.word with hT
  have hw : ((T.map fun a => ofPassage (.inl a)) ++ T.map fun a => ofPassage (.inr a)).Perm
      (G.word.map ofPassage) := by
    refine List.Perm.trans ?_ ((WKnot.perm_tails_heads G.word).symm.map ofPassage)
    rw [List.map_append, List.map_map, List.map_map]
    exact List.Perm.append_left _ (hp.symm.map _)
  refine isGaussWord_of_perm hw fun p hp => ?_
  have hnd : (T.map Prod.fst).Nodup := hr ▸ List.nodup_range
  have hsing : ∀ a ∈ T, (T.filter fun b => b.1 = a.1) = [a] := fun a ha => by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
      ((List.Nodup.of_map _ hnd).filter _) (List.nodup_singleton a)).2 fun b => ?_)
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun h => List.inj_on_of_nodup_map hnd h.1 ha h.2, by rintro rfl; exact ⟨ha, rfl⟩⟩
  have hfil : ∀ a ∈ T, (((T.map fun a => ofPassage (.inl a)) ++
      T.map fun a => ofPassage (.inr a)).filter fun q => q.name = a.1) =
        [ofPassage (.inl a), ofPassage (.inr a)] := fun a ha => by
    rw [List.filter_append, List.filter_map, List.filter_map]
    change (T.filter fun b => b.1 = a.1).map _ ++ (T.filter fun b => b.1 = a.1).map _ = _
    rw [hsing a ha]
    rfl
  obtain hp | hp := List.mem_append.1 hp
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact .of_eq (hfil a ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact (List.Perm.of_eq (hfil a ha)).trans (List.Perm.swap _ _ _)

/-! ### Descending words -/

/-- The diagram with one kink, passed first over and then under, is descending. -/
theorem isDescending_kink : IsDescending [tail 1 1, head 1 1] := by decide

/-- If the kink is passed first under, its arrow points to the left. -/
theorem not_arrowsPointRight_kink : ¬ ArrowsPointRight [head 1 1, tail 1 1] := by decide

/-- The diagram of the trefoil is not descending. -/
theorem not_arrowsPointRight_trefoil :
    ¬ ArrowsPointRight [tail 1 1, head 2 1, tail 3 1, head 1 1, tail 2 1, head 3 1] := by decide

/-- The right end of a chord may follow an end of an arrow. -/
theorem isDescending_chord_over_chord_under :
    IsDescending [chordEnd 0 1, tail 1 1, chordEnd 0 1, head 1 1] := by decide

/-- The left end of a chord may not follow the tail of an arrow, even if all arrows point to the
right. -/
theorem not_isDescending_over_chord :
    ArrowsPointRight [tail 1 1, chordEnd 0 1, head 1 1, chordEnd 0 1] ∧
      ¬ IsDescending [tail 1 1, chordEnd 0 1, head 1 1, chordEnd 0 1] := by decide

/-- The left end of a chord may not follow the head of an arrow. -/
theorem not_isDescending_under_chord :
    ¬ IsDescending [tail 1 1, head 1 1, chordEnd 0 1, chordEnd 0 1] := by decide

/-- For a word without chords, being descending means that all arrows point to the right. -/
theorem isDescending_iff_arrowsPointRight {ι : Type*} (w : List (Letter ι))
    (hc : ∀ p ∈ w, ¬ p.isChordEnd) : IsDescending w ↔ ArrowsPointRight w :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ j _ _ hj => absurd hj (hc _ (List.getElem_mem j.isLt))⟩⟩

/-- The arrows of the word of a based Gauss diagram point to the right exactly when every head
comes after its tail. -/
theorem arrowsPointRight_gaussWord_iff (D : BasedGaussDiagram) :
    ArrowsPointRight (gaussWord D) ↔ ∀ i, D.isHead i = true → D.partner i < i := by
  have hlen : (gaussWord D).length = 2 * D.arrows := by simp [gaussWord]
  constructor
  · intro h i hi
    have h1 := h ⟨D.partner i, by rw [hlen]; exact (D.partner i).isLt⟩
      ⟨i, by rw [hlen]; exact i.isLt⟩
    simp only [gaussWord, List.getElem_ofFn, Fin.getElem_fin, Fin.eta, D.isHead_partner,
      D.partner_partner, D.sign_partner, hi] at h1
    exact h1 rfl rfl
  · intro h i j hi hij
    obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    rw [hlen] at hi' hj'
    have hbi : D.isHead ⟨i, hi'⟩ = false := by
      cases hb : D.isHead ⟨i, hi'⟩
      · rfl
      · simp [gaussWord, hb, isTail] at hi
    have hbj : D.isHead ⟨j, hj'⟩ = true := by
      cases hb : D.isHead ⟨j, hj'⟩
      · simp [gaussWord, hbi, hb, opposite] at hij
      · rfl
    have hp : ⟨j, hj'⟩ = D.partner ⟨i, hi'⟩ := by
      apply Fin.ext
      simpa [gaussWord, hbi, hbj, opposite, name] using congrArg name hij
    have := h _ hbj
    rw [hp, D.partner_partner, ← hp] at this
    exact this

/-- The Gauss word of a regular diagram of a long knot has all its arrows pointing to the right
exactly when every crossing is passed first over and then under. -/
theorem arrowsPointRight_iff_forall_crossing (K : Knot.LongKnot) (D : BasedGaussDiagram)
    (h : K.HasGaussDiagram D) :
    ArrowsPointRight (gaussWord D) ↔
      ∀ s t, s < t → K.proj s = K.proj t → K t 2 < K s 2 := by
  obtain ⟨hreg, θ, hθ, hpt, -, hall⟩ := h
  rw [arrowsPointRight_gaussWord_iff]
  constructor
  · intro h s t hst hproj
    obtain ⟨i, rfl⟩ := hall s t hst.ne hproj
    obtain ⟨j, rfl⟩ := hall t (θ i) hst.ne' hproj.symm
    have hij : i < j := hθ.lt_iff_lt.1 hst
    have hj : j = D.partner i := by
      obtain h1 | h1 | h1 := hreg.2.2 (θ j) (θ i) (θ (D.partner i)) hproj.symm (hpt i).1
      · exact absurd h1 hst.ne'
      · exact absurd (hθ.injective h1).symm (BasedGaussDiagram.Tests.partner_ne D i)
      · exact hθ.injective h1
    have hi : D.isHead i = false := by
      cases hb : D.isHead i
      · rfl
      · exact absurd (hj ▸ h i hb) hij.asymm
    have h2 := (hpt j).2.1 (by rw [hj, D.isHead_partner, hi]; rfl)
    rwa [hj, D.partner_partner, ← hj] at h2
  · intro h i hi
    by_contra hlt
    have h1 : i < D.partner i :=
      lt_of_le_of_ne (not_lt.1 hlt) (BasedGaussDiagram.Tests.partner_ne D i).symm
    exact lt_asymm ((hpt i).2.1 hi) (h _ _ (hθ h1) (hpt i).1)

end Published.GaussDiagram.GaussWordSanity
