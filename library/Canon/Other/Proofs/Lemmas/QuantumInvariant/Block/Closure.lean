import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureRotation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TurningParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.WordMap

/-!
# Closed words of blocks

A word whose strands are replaced by blocks of parallel strands is closed up on the right.
Conjugating the word by a letter, the grid of two blocks, gives a plain isotopic diagram, and the
sign and weights of the crossings multiply up over the letters.

## Main definitions

* `Canon.BraidWord.blockSlices`, `Canon.BraidWord.blockClosure`

## Main results

* `Canon.BraidWord.plainIsotopic_blockClosure_conj`
* `Canon.BraidWord.framedWeight_blockSlices_cons`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

variable {κ : Type} [DecidableEq κ] {G : Type*} [CommGroup G] [HasDistribNeg G] (k : κ) (θ : κ → G)

/-- Isotopy keeps the parity times the weights. -/
theorem WordIsotopic.framedWeight_eq {s t : List (TangleEnd κ)}
    {w w' : List (Slice κ (NoCoupon κ))} (h : WordIsotopic s t w w') :
    framedWeight k θ w = framedWeight k θ w' := by
  rw [framedWeight, framedWeight, turningParity_eq_of_plainIsotopic (G := G) k h.plain]
  refine congrArg (_ * ·) ?_
  obtain ⟨h₁, h₂, e⟩ := h
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) s t, d.Equivalent d' →
      selfWeight θ d.slices = selfWeight θ d'.slices from this _ _ e
  intro d d' e
  induction e with
  | rel d d' hs =>
    obtain ⟨b, a, v, v', l, r, hm | hm, hd, hd'⟩ := hs
    · simp [hd, hd', hm.selfWeight_eq θ]
    · obtain ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := hm <;> exact box.elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A strand that passes a bundle has the product of the weights of its crossings. -/
theorem framedWeight_passRight (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    framedWeight k θ (passRight x o s) =
      (s.map fun y => framedWeight k θ [⟨[], .crossing x y o, []⟩]).prod
  | [] => by simp [passRight, framedWeight, turningParity, selfWeight]
  | a :: s => by
    rw [passRight, ← List.singleton_append, framedWeight_append, framedWeight_whisker,
      framedWeight_passRight x o s, List.map_cons, List.prod_cons]
    rfl

/-- Two bundles that cross have the product of the weights of their crossings. -/
theorem framedWeight_braidWord (o : Bool) : ∀ s t : List (TangleEnd κ),
    framedWeight k θ (braidWord o s t) =
      (s.map fun x => (t.map fun y => framedWeight k θ [⟨[], .crossing x y o, []⟩]).prod).prod
  | [], t => by simp [framedWeight, turningParity, selfWeight]
  | a :: s, t => by
    rw [braidWord, framedWeight_append, framedWeight_whisker, framedWeight_whisker,
      framedWeight_braidWord o s t, framedWeight_passRight, List.map_cons, List.prod_cons,
      mul_comm]

/-- Nested minima have a sign for each upward end of the colour. -/
theorem framedWeight_cupsWord : ∀ A : List (TangleEnd κ),
    framedWeight k θ (cupsWord A) = (-1) ^ A.countP (fun a => decide (a = (k, true)))
  | [] => by simp [cupsWord, framedWeight, turningParity, selfWeight]
  | a :: A => by
    rw [cupsWord, ← List.singleton_append, framedWeight_append, framedWeight_whisker,
      framedWeight_cupsWord A, List.countP_cons, pow_add, mul_comm]
    refine congrArg (_ * ·) ?_
    by_cases h : a = (k, true) <;>
      simp [h, framedWeight, turningParity, selfWeight, Slice.turningFactor, Slice.selfFactor]

/-- Nested maxima have a sign for each downward end of the colour. -/
theorem framedWeight_capsWord : ∀ A : List (TangleEnd κ),
    framedWeight k θ (capsWord A) = (-1) ^ A.countP (fun a => decide (a = (k, false)))
  | [] => by simp [capsWord, framedWeight, turningParity, selfWeight]
  | a :: A => by
    rw [capsWord, framedWeight_append, framedWeight_whisker, framedWeight_capsWord A,
      List.countP_cons, pow_add]
    refine congrArg (_ * ·) ?_
    by_cases h : a = (k, false) <;>
      simp [h, framedWeight, turningParity, selfWeight, Slice.turningFactor, Slice.selfFactor]

end SlicedTangle

namespace BraidWord

open SlicedTangle

variable {κ κ' : Type} {n : ℕ} (B : κ → List (TangleEnd κ'))

/-- The ends beside the two places of a letter stay. -/
theorem take_drop_coloursAbove (c : Fin (n + 1) → κ) (i : Fin n) :
    (upEnds (coloursAbove c i)).take (i : ℕ) = (upEnds c).take i ∧
      (upEnds (coloursAbove c i)).drop (i + 2) = (upEnds c).drop (i + 2) := by
  have ht := tgt_letterSlice (Coupon := NoCoupon κ) c (i, true)
  rw [← ht]
  have hlen : ((upEnds c).take (i : ℕ)).length = i := by
    simp [upEnds_eq_ofFn]
    omega
  exact ⟨List.take_left' hlen, (congrArg (List.drop _) (List.append_assoc _ _ _).symm).trans
    (List.drop_left' (by simp [hlen, letterSlice, Generator.tgt]))⟩

/-- The line of blocks at a letter. -/
theorem blockLine_letter (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    blockLine B (upEnds c) = blockLine B ((upEnds c).take l.1) ++
        (B (c l.1.castSucc) ++ B (c l.1.succ) ++ blockLine B ((upEnds c).drop (l.1 + 2))) ∧
      blockLine B (upEnds (coloursAbove c l.1)) = blockLine B ((upEnds c).take l.1) ++
        (B (c l.1.succ) ++ B (c l.1.castSucc) ++ blockLine B ((upEnds c).drop (l.1 + 2))) := by
  constructor
  · conv_lhs => rw [← src_letterSlice (Coupon := NoCoupon κ) c l]
    simp [blockLine, letterSlice, Slice.src, Generator.src]
  · rw [← tgt_letterSlice (Coupon := NoCoupon κ) c l]
    simp [blockLine, letterSlice, Slice.tgt, Generator.tgt]

/-- The grid of a letter is the crossing of the two blocks. -/
theorem wordIsotopic_letterGrid (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    WordIsotopic (Coupon := NoCoupon κ') (blockLine B (upEnds c))
        (blockLine B (upEnds (coloursAbove c l.1)))
        (natSlices (blockLine B (upEnds c)) (letterGrid B c l))
        ((braidWord l.2 (B (c l.1.castSucc)) (B (c l.1.succ))).map (Slice.whisker ·
          (blockLine B ((upEnds c).take l.1)) (blockLine B ((upEnds c).drop (l.1 + 2))))) ∧
      natEnds (blockLine B (upEnds c)) (letterGrid B c l) =
        blockLine B (upEnds (coloursAbove c l.1)) := by
  obtain ⟨e, e'⟩ := blockLine_letter B c l
  obtain ⟨g₁, g₂⟩ := natSlices_window (Coupon := NoCoupon κ')
    (blockLine B ((upEnds c).take l.1)) (B (c l.1.castSucc) ++ B (c l.1.succ))
    (blockLine B ((upEnds c).drop (l.1 + 2)))
    ((revGrid (B (c l.1.succ)).length (B (c l.1.castSucc)).length).map (·, l.2)) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have := add_two_le_of_mem_revGrid hi
      rw [List.length_append]
      simp only
      omega)
  obtain ⟨giso, gend⟩ := wordIsotopic_revGrid (Coupon := NoCoupon κ') l.2 (B (c l.1.castSucc))
    (B (c l.1.succ))
  rw [gend] at g₂
  rw [e, e']
  exact ⟨(show natSlices (Coupon := NoCoupon κ') _ (letterGrid B c l) = _ from g₁) ▸
    giso.whisker _ _, g₂⟩

/-- The slices of a word of blocks. -/
def blockSlices (c : Fin (n + 1) → κ) (v : BraidWord (n + 1)) :
    List (Slice κ' (NoCoupon κ')) :=
  natSlices (blockLine B (upEnds c)) (blockWordLetters B c v)

theorem blockSlices_cons (c : Fin (n + 1) → κ) (l : Fin n × Bool) (v : BraidWord (n + 1)) :
    blockSlices B c (l :: v : BraidWord (n + 1)) =
      natSlices (blockLine B (upEnds c)) (letterGrid B c l) ++
        blockSlices B (coloursAbove c l.1) v := by
  rw [blockSlices, blockWordLetters, natSlices_append, (wordIsotopic_letterGrid B c l).2]
  rfl

theorem isPath_blockSlices : ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    IsPath (blockLine B (upEnds c)) (blockSlices B c v) (blockLine B (upEnds (topColours c v)))
  | [], _ => rfl
  | l :: v, c => by
    rw [blockSlices_cons]
    exact (wordIsotopic_letterGrid B c l).1.isPath_left.append
      (isPath_blockSlices v (coloursAbove c l.1))

theorem blockSlices_append : ∀ (u v : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    blockSlices B c (u ++ v : BraidWord (n + 1)) =
      blockSlices B c u ++ blockSlices B (topColours c u) v
  | [], _, _ => rfl
  | l :: u, v, c => by
    rw [List.cons_append, blockSlices_cons, blockSlices_cons, blockSlices_append u v,
      topColours_cons, List.append_assoc]

/-- A word of blocks closed up on the right. -/
def blockClosure (c : Fin (n + 1) → κ) (v : BraidWord (n + 1)) :
    List (Slice κ' (NoCoupon κ')) :=
  rightClosure (blockLine B (upEnds c)) (blockSlices B c v)

/-- A letter and its inverse cancel. -/
theorem wordIsotopic_blockSlices_pair (c : Fin (n + 1) → κ) (i : Fin n) :
    WordIsotopic (blockLine B (upEnds c)) (blockLine B (upEnds c))
      (blockSlices B c ([(i, true), (i, false)] : BraidWord (n + 1))) [] := by
  obtain ⟨e, -⟩ := blockLine_letter B c (i, true)
  have h₁ := (wordIsotopic_letterGrid B c (i, true)).1
  have h₂ := (wordIsotopic_letterGrid B (coloursAbove c i) (i, false)).1
  have hc : coloursAbove c i i.castSucc = c i.succ ∧ coloursAbove c i i.succ = c i.castSucc := by
    simp [coloursAbove]
  simp only [coloursAbove_twice, hc, (take_drop_coloursAbove c i).1,
    (take_drop_coloursAbove c i).2] at h₂
  have h₃ := ((wordIsotopic_braidWord_back (Coupon := NoCoupon κ') true (B (c i.castSucc))
    (B (c i.succ))).whisker (blockLine B ((upEnds c).take i))
      (blockLine B ((upEnds c).drop (i + 2)))).cast e.symm e.symm
  rw [List.map_append] at h₃
  have h : blockSlices B c ([(i, true), (i, false)] : BraidWord (n + 1)) =
      natSlices (blockLine B (upEnds c)) (letterGrid B c (i, true)) ++
        natSlices (blockLine B (upEnds (coloursAbove c i)))
          (letterGrid B (coloursAbove c i) (i, false)) := by
    rw [blockSlices_cons, blockSlices_cons]
    simp [blockSlices, blockWordLetters, natSlices]
  rw [h]
  exact (h₁.append h₂).trans h₃

/-- **Conjugation by a letter keeps the closure of blocks.** -/
theorem plainIsotopic_blockClosure_conj (c : Fin (n + 1) → κ) (v : BraidWord (n + 1))
    (hc : topColours c v = c) (i : Fin n) :
    PlainIsotopic [] [] (blockClosure B c v)
      (blockClosure B (coloursAbove c i)
        (((i, false) : Fin (n + 1 - 1) × Bool) :: (v ++ [((i, true) : Fin (n + 1 - 1) × Bool)]) :
            BraidWord (n + 1))) := by
  set c' := coloursAbove c i with hc'
  have htop : topColours c' ([(i, false)] : BraidWord (n + 1)) = c := by
    rw [topColours_cons, hc', coloursAbove_twice]
    rfl
  have pu : IsPath (blockLine B (upEnds c')) (blockSlices B c' ([(i, false)] : BraidWord (n + 1)))
      (blockLine B (upEnds c)) := htop ▸ isPath_blockSlices B ([(i, false)] : BraidWord (n + 1)) c'
  have pv : IsPath (blockLine B (upEnds c)) (blockSlices B c v) (blockLine B (upEnds c)) := by
    simpa only [hc] using isPath_blockSlices B v c
  have pl : IsPath (blockLine B (upEnds c)) (blockSlices B c ([(i, true)] : BraidWord (n + 1)))
      (blockLine B (upEnds c')) := isPath_blockSlices B ([(i, true)] : BraidWord (n + 1)) c
  have h := plainIsotopic_rightClosure_comm pu (pv.append pl)
  have hcancel := (wordIsotopic_blockSlices_pair B c i).appendLeft pv
  have hclose := ((((hcancel.whisker [] (dualEnds (blockLine B (upEnds c)))).cast
    (s' := blockLine B (upEnds c) ++ dualEnds (blockLine B (upEnds c)))
    (t' := blockLine B (upEnds c) ++ dualEnds (blockLine B (upEnds c))) (by simp)
    (by simp)).appendRight (isPath_capsWord _)).appendLeft (isPath_cupsWord _)).plain
  have hpair : blockSlices B c ([(i, true), (i, false)] : BraidWord (n + 1)) =
      blockSlices B c ([(i, true)] : BraidWord (n + 1)) ++
        blockSlices B c' ([(i, false)] : BraidWord (n + 1)) :=
    blockSlices_append B ([(i, true)] : BraidWord (n + 1)) [(i, false)] c
  rw [hpair, List.append_nil] at hclose
  simp only [rightClosure, List.append_assoc, List.map_append] at h hclose
  rw [blockClosure, blockClosure, show (((i, false) : Fin (n + 1 - 1) × Bool) ::
      (v ++ [((i, true) : Fin (n + 1 - 1) × Bool)]) : BraidWord (n + 1)) =
      (([(i, false)] : BraidWord (n + 1)) ++ (v ++ [((i, true) : Fin (n + 1 - 1) × Bool)]) :
      BraidWord (n + 1)) from rfl, blockSlices_append, htop, blockSlices_append, hc]
  simp only [rightClosure, List.append_assoc, List.map_append]
  exact hclose.symm.trans h.symm

/-- The letters of a word of blocks depend on the lengths of the blocks alone. -/
theorem blockWordLetters_congr {κ'' : Type*} (B' : κ → List (TangleEnd κ''))
    (h : ∀ k, (B' k).length = (B k).length) : ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    blockWordLetters B' c v = blockWordLetters B c v
  | [], _ => rfl
  | l :: v, c => by
    rw [blockWordLetters, blockWordLetters, blockWordLetters_congr B' h v]
    simp only [letterGrid, h, List.length_flatMap]

/-- The letters of a word of blocks stay on the line of blocks. -/
theorem add_two_le_of_mem_blockWordLetters : ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    ∀ y ∈ blockWordLetters B c v, y.1 + 2 ≤ (blockLine B (upEnds c)).length
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | l :: v, c => fun y h => by
    rw [blockWordLetters, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨e, -⟩ := blockLine_letter B c l
      simp only [letterGrid, List.map_map, List.mem_map] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := add_two_le_of_mem_revGrid hi
      rw [e]
      simp only [blockLine, Function.comp_apply, Prod.map_apply, List.length_append]
      omega
    · refine (add_two_le_of_mem_blockWordLetters v _ y h).trans_eq ?_
      rw [(blockLine_letter B c l).1, (blockLine_letter B c l).2]
      simp only [List.length_append]
      omega

/-- A closed word of blocks of upward strands is a closed-up braid word. -/
theorem exists_closeUp_eq_blockClosure (B₀ : κ → List κ') {m : ℕ} (c : Fin (n + 1) → κ)
    (v : BraidWord (n + 1)) (hc : topColours c v = c)
    (hm : ((List.ofFn c).flatMap B₀).length = m + 1) :
    ∃ (v₂ : BraidWord (m + 1)) (c₂ : Fin (m + 1) → κ') (hc₂ : topColours c₂ v₂ = c₂),
      List.ofFn c₂ = (List.ofFn c).flatMap B₀ ∧
      (v₂.map fun a => ((a.1 : ℕ), a.2)) =
        blockWordLetters (fun k => (B₀ k).map (·, true)) c v ∧
      (closeUp (cutClosure (Coupon := NoCoupon κ') c₂ v₂ hc₂)).slices =
        blockClosure (fun k => (B₀ k).map (·, true)) c v := by
  set B' : κ → List (TangleEnd κ') := fun k => (B₀ k).map (·, true) with hB'
  obtain ⟨c₂, hflat⟩ : ∃ c₂ : Fin (m + 1) → κ', List.ofFn c₂ = (List.ofFn c).flatMap B₀ :=
    ⟨((List.ofFn c).flatMap B₀).get ∘ Fin.cast hm.symm,
      List.ext_getElem (by rw [List.length_ofFn, hm]) fun i _ _ => List.getElem_ofFn _⟩
  have hline : blockLine B' (upEnds c) = upEnds c₂ := by
    rw [upEnds_eq_ofFn c₂, ← Function.comp_def (fun x => (x, true)) c₂, ← List.map_ofFn, hflat,
      List.map_flatMap, blockLine, upEnds_eq_ofFn, ← Function.comp_def (fun k => (k, true)) c,
      ← List.map_ofFn, List.flatMap_map]
  have hlen : (blockLine B' (upEnds c)).length = m + 1 := by rw [hline]; simp [upEnds_eq_ofFn]
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : BraidWord (m + 1),
      (v₂.map fun a => ((a.1 : ℕ), a.2)) = blockWordLetters B' c v :=
    ⟨CableFormula.toWord (m + 1) (blockWordLetters B' c v),
      CableFormula.natLetters_toWord fun y hy =>
        hlen ▸ add_two_le_of_mem_blockWordLetters B' v c y hy⟩
  obtain ⟨hs, he⟩ := wordSlices_eq_natSlices (Coupon := NoCoupon κ') v₂ c₂
  have hc₂ : topColours c₂ v₂ = c₂ := by
    have h := isPath_blockSlices B' v c
    have h' := isPath_wordSlices (Coupon := NoCoupon κ') c₂ v₂
    rw [hs, hv₂, ← hline] at h'
    rw [hc] at h
    have e := (IsPath.tgt_unique h h').symm.trans hline
    rw [upEnds_eq_ofFn, upEnds_eq_ofFn] at e
    funext i
    exact congrArg Prod.fst (congrFun (List.ofFn_injective e) i)
  refine ⟨v₂, c₂, hc₂, hflat, hv₂, ?_⟩
  rw [slices_closeUp_eq_rightClosure, blockClosure, blockSlices, hs, hv₂, hline]

variable [DecidableEq κ'] {G : Type*} [CommGroup G] [HasDistribNeg G] (k : κ') (θ : κ' → G)

/-- A letter multiplies the sign and weights by those of the crossings of its two blocks. -/
theorem framedWeight_blockSlices_cons (c : Fin (n + 1) → κ) (l : Fin n × Bool)
    (v : BraidWord (n + 1)) :
    framedWeight k θ (blockSlices B c (l :: v : BraidWord (n + 1))) =
      ((B (c l.1.castSucc)).map fun x => ((B (c l.1.succ)).map fun y =>
        framedWeight k θ [⟨[], .crossing x y l.2, []⟩]).prod).prod *
      framedWeight k θ (blockSlices B (coloursAbove c l.1) v) := by
  rw [blockSlices_cons, framedWeight_append,
    (wordIsotopic_letterGrid B c l).1.framedWeight_eq k θ, framedWeight_whisker,
    framedWeight_braidWord]

/-- Closing up adds a sign for each strand of the colour. -/
theorem framedWeight_blockClosure (c : Fin (n + 1) → κ) (v : BraidWord (n + 1)) :
    framedWeight k θ (blockClosure B c v) =
      (-1) ^ (blockLine B (upEnds c)).countP (fun a => decide (a.1 = k)) *
        framedWeight k θ (blockSlices B c v) := by
  have h : ∀ A : List (TangleEnd κ'), A.countP (fun a => decide (a.1 = k)) =
      A.countP (fun a => decide (a = (k, true))) + A.countP (fun a => decide (a = (k, false))) := by
    intro A
    induction A with
    | nil => rfl
    | cons a A ih =>
      obtain ⟨x, d⟩ := a
      simp only [List.countP_cons, ih]
      cases d <;> simp [Prod.ext_iff] <;> omega
  rw [blockClosure, rightClosure, framedWeight_append, framedWeight_append, framedWeight_whisker,
    framedWeight_cupsWord, framedWeight_capsWord, h, pow_add]
  rw [mul_assoc, mul_comm (framedWeight k θ _)]

end BraidWord

end Canon

end
