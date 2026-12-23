/-
Tests for the sliced diagrams of coloured tangles with coupons.
-/
import Canon.Diagram.Sliced
import Canon.FoamCategories.Webster.Diagram
import Canon.Published3.Tangle.SlicedTangle
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Tests for sliced diagrams of coloured tangles

* The ends of the elementary tangles, and of a crossing beside other strands.
* The Hopf link and the trefoil are sliced diagrams without ends; their pictures have two
  components and one component.
* A coupon leads from its lower ends to its upper ends, and a strand cannot end elsewhere.
* Without coupons there is a diagram between two rows exactly when every colour runs upwards in
  both of them equally often, strands that run downwards being subtracted.
* Without coupons the sliced diagrams are the diagrams `FoamCat.Webster.Diagram`, which list the
  rows between the slices.
* Without coupons and colours they are sliced diagrams in the sense of `Diagram.IsSliced`, with
  the directions of the strands as an orientation.
-/

namespace Published3.SlicedTangleSanity

open Diagram.Layered

universe u v

section Ends

variable {I : Type u} {K : Type v} (bot top : K → List (TangleEnd I))

/-- The two ends of a crossing exchange their places. -/
theorem ends_cross (a b : TangleEnd I) (over : Bool) :
    ElementaryTangle.bottom bot (.cross a b over) = [a, b] ∧
      ElementaryTangle.top top (.cross a b over) = [b, a] :=
  ⟨rfl, rfl⟩

/-- An arc with a minimum has both ends above: the strand runs down at one of them and up at the
other one. -/
theorem ends_cup (i : I) : ElementaryTangle.bottom bot (.cup (i, false)) = [] ∧
    ElementaryTangle.top top (.cup (i, false)) = [(i, false), (i, true)] ∧
    ElementaryTangle.top top (.cup (i, true)) = [(i, true), (i, false)] :=
  ⟨rfl, rfl, rfl⟩

/-- An arc with a maximum has both ends below: the strand runs up at one of them and down at the
other one. -/
theorem ends_cap (i : I) : ElementaryTangle.top top (.cap (i, false)) = [] ∧
    ElementaryTangle.bottom bot (.cap (i, false)) = [(i, true), (i, false)] ∧
    ElementaryTangle.bottom bot (.cap (i, true)) = [(i, false), (i, true)] :=
  ⟨rfl, rfl, rfl⟩

/-- Of five strands that run upwards the second one and the third one cross. -/
theorem ends_beside (over : Bool) (bot top : K → List (TangleEnd ℕ)) :
    SimpleTangle.bottom bot ([(1, true)], .cross (2, true) (3, true) over, [(4, true), (5, true)]) =
        [(1, true), (2, true), (3, true), (4, true), (5, true)] ∧
      SimpleTangle.top top ([(1, true)], .cross (2, true) (3, true) over, [(4, true), (5, true)]) =
        [(1, true), (3, true), (2, true), (4, true), (5, true)] :=
  ⟨rfl, rfl⟩

/-- A coupon leads from its lower ends to its upper ends. -/
theorem nonempty_coupon (k : K) : Nonempty (SlicedTangle bot top (bot k) (top k)) :=
  ⟨[([], .node k, [])], by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.node]⟩

/-- A strand that runs upwards cannot start at a coupon at which a strand from below ends. -/
theorem isEmpty_coupon : IsEmpty
    (SlicedTangle (fun _ : Unit => [((), true)]) (fun _ : Unit => []) [] [((), true)]) := by
  suffices h : ∀ (s t : List (TangleEnd Unit)) (w : List (SimpleTangle Unit Unit)),
      IsPath TangleEnd.flip (fun _ => [((), true)]) (fun _ => []) s w t →
        t.count ((), true) + s.count ((), false) ≤ s.count ((), true) + t.count ((), false) from
    ⟨fun T => absurd (h _ _ _ T.2) (by simp)⟩
  intro s t w h
  induction w generalizing s with
  | nil => exact h ▸ le_rfl
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih _ h
    obtain ⟨p, _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨x, y, _⟩, q⟩ := l
    all_goals
      simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, TangleEnd.flip, List.count_cons] at this ⊢
      omega

end Ends

section Existence

variable {I : Type u} {K : Type v} (bot top : K → List (TangleEnd I))

/-- A permutation of strands is drawn by crossings. -/
theorem nonempty_of_perm {s t : List (TangleEnd I)} (h : s.Perm t) :
    Nonempty (SlicedTangle bot top s t) := by
  induction h with
  | nil => exact ⟨.id []⟩
  | cons x _ ih => exact ⟨ih.some.whiskerLeft [x]⟩
  | swap x y l => exact ⟨(SlicedTangle.ofElementary (Piece.cross y x true)).whiskerRight l⟩
  | trans _ _ ih ih' => exact ⟨ih.some.comp ih'.some⟩

/-- A row in which every colour runs upwards as often as downwards is closed by caps. -/
theorem nonempty_nil [DecidableEq I] (s : List (TangleEnd I))
    (h : ∀ i, s.count (i, true) = s.count (i, false)) : Nonempty (SlicedTangle bot top s []) := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    match s, h, hn with
    | [], _, _ => exact ⟨.id []⟩
    | (i, b) :: s, h, hn =>
      have hm : (i, !b) ∈ s := by
        have := h i
        cases b <;> simp only [List.count_cons_self, List.count_cons_of_ne, ne_eq, Prod.mk.injEq,
          true_and, reduceCtorEq, not_false_eq_true] at this
        all_goals exact List.count_pos_iff.1 (this ▸ Nat.succ_pos _)
      obtain ⟨s', hs'⟩ : ∃ s', s.Perm ((i, !b) :: s') := ⟨_, List.perm_cons_erase hm⟩
      obtain ⟨T⟩ := ih s'.length (by
          have := hs'.length_eq
          simp only [List.length_cons] at this hn
          omega) s' (fun j => by
        have := h j
        simp only [List.count_cons, hs'.count_eq] at this
        cases b <;> simp_all) rfl
      obtain ⟨P⟩ := nonempty_of_perm bot top (hs'.cons (i, b))
      have C : SlicedTangle bot top ([(i, b), (i, !b)] ++ s') ([] ++ s') := by
        cases b
        exacts [(SlicedTangle.ofElementary (Piece.cap (i, true))).whiskerRight _,
          (SlicedTangle.ofElementary (Piece.cap (i, false))).whiskerRight _]
      exact ⟨P.comp (C.comp T)⟩

/-- The strands `t` and as many strands of the other directions are opened by cups. -/
theorem nonempty_flip (t : List (TangleEnd I)) :
    Nonempty (SlicedTangle bot top [] (t.map TangleEnd.flip ++ t)) := by
  induction t with
  | nil => exact ⟨.id []⟩
  | cons x t ih =>
    have C : SlicedTangle bot top ([] ++ (t.map TangleEnd.flip ++ t))
        ([x, x.flip] ++ (t.map TangleEnd.flip ++ t)) :=
      (SlicedTangle.ofElementary (Piece.cup x)).whiskerRight _
    obtain ⟨P⟩ := nonempty_of_perm bot top (s := [x, x.flip] ++ (t.map TangleEnd.flip ++ t))
      (t := (x :: t).map TangleEnd.flip ++ x :: t) (by
        simpa using (List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons x.flip))
    exact ⟨(ih.some.comp C).comp P⟩

end Existence

/-- **Which tangles exist.**  Without coupons there is a diagram from the row `s` to the row `t`
exactly when every colour has the same number of strands in both rows, those that run downwards
being subtracted from those that run upwards. -/
theorem nonempty_iff {I : Type} [DecidableEq I] (bot top : Empty → List (TangleEnd I))
    (s t : List (TangleEnd I)) :
    Nonempty (SlicedTangle bot top s t) ↔
      ∀ i, s.count (i, true) + t.count (i, false) = t.count (i, true) + s.count (i, false) := by
  constructor
  · rintro ⟨w, h⟩ i
    induction w generalizing s with
    | nil => exact h ▸ rfl
    | cons l w ih =>
      obtain ⟨rfl, h⟩ := h
      have := ih _ h
      obtain ⟨p, g | ⟨j, b⟩ | ⟨j, b⟩ | ⟨x, y, over⟩, q⟩ := l
      · exact g.elim
      all_goals
        simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, TangleEnd.flip, List.count_append,
          List.count_cons, List.count_nil] at this ⊢
      · cases b <;> by_cases hj : j = i <;> simp_all <;> omega
      · cases b <;> by_cases hj : j = i <;> simp_all <;> omega
      · omega
  · intro h
    have hc : ∀ (i : I) (b : Bool), (t.map TangleEnd.flip).count (i, b) = t.count (i, !b) :=
      fun i b => by
        conv_lhs => rw [← Bool.not_not b]
        exact List.count_map_of_injective t TangleEnd.flip
          (fun x y h => by simpa [TangleEnd.flip, Prod.ext_iff] using h) (i, !b)
    obtain ⟨C⟩ := nonempty_flip bot top t
    obtain ⟨D⟩ := nonempty_nil bot top (s ++ t.map TangleEnd.flip) fun i => by
      simpa [List.count_append, hc, add_comm] using h i
    have C' : SlicedTangle bot top s (s ++ t.map TangleEnd.flip ++ t) := by
      simpa using C.whiskerLeft s
    exact ⟨C'.comp (D.whiskerRight t)⟩

/-- A strand cannot end without a coupon. -/
theorem isEmpty_end {I : Type} [DecidableEq I] (bot top : Empty → List (TangleEnd I))
    (e : TangleEnd I) : IsEmpty (SlicedTangle bot top [e] []) := by
  rw [← not_nonempty_iff, nonempty_iff]
  obtain ⟨i, _ | _⟩ := e <;> exact fun h => by simpa using h i

section Webster

open FoamCat.Webster KLRAlgebra

variable {P : Type u} {E : Type v} {n m : ℕ}

/-- A row around two neighbours. -/
theorem row_eq (r : Fin n → E) (c : ℕ) (hc : c + 1 < n) :
    List.ofFn r = (List.ofFn r).take c ++ [r ⟨c, by omega⟩, r ⟨c + 1, hc⟩] ++
      (List.ofFn r).drop (c + 2) := by
  conv_lhs => rw [← List.take_append_drop c (List.ofFn r),
    List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simpa using hc)]
  simp

/-- A crossing exchanges two neighbours of a row. -/
theorem row_crossing (r : Fin n → E) (i : Fin (n - 1)) :
    List.ofFn (r ∘ ⇑(crossingPerm i)⁻¹) =
      (List.ofFn r).take i ++ [r (hi i), r (lo i)] ++ (List.ofFn r).drop (i + 2) := by
  have hi' := i.isLt
  have hs : (crossingPerm i)⁻¹ = crossingPerm i := Equiv.swap_inv _ _
  have h (c : ℕ) (hc : c < n) (h1 : c ≠ i) (h2 : c ≠ i + 1) :
      crossingPerm i ⟨c, hc⟩ = ⟨c, hc⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff, lo] using h1)
      (by simpa [Fin.ext_iff, hi] using h2)
  rw [hs, row_eq _ i (by omega)]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · refine List.ext_getElem (by simp) fun c h1 h2 => ?_
    simp only [List.length_take, List.length_ofFn] at h1
    simp [h c (by omega) (by omega) (by omega)]
  · have h1 : crossingPerm i ⟨i, by omega⟩ = hi i := Equiv.swap_apply_left _ _
    have h2 : crossingPerm i ⟨i + 1, by omega⟩ = lo i := Equiv.swap_apply_right _ _
    simp [h1, h2]
  · refine List.ext_getElem (by simp) fun c h1 h2 => ?_
    simp only [List.length_drop, List.length_ofFn] at h1
    simp [h (i + 2 + c) (by omega) (by omega) (by omega)]

/-- Leaving out two neighbours of a row. -/
theorem row_gapSkip (r : Fin (n + 2) → E) (j : Fin (n + 1)) :
    List.ofFn (r ∘ gapSkip j) = (List.ofFn r).take j ++ (List.ofFn r).drop (j + 2) := by
  have hj := j.isLt
  refine List.ext_getElem (by simp; omega) fun c h h' => ?_
  simp only [List.length_ofFn] at h
  simp only [List.getElem_append, List.length_take, List.length_ofFn, List.getElem_take,
    List.getElem_ofFn, List.getElem_drop, Function.comp_apply,
    min_eq_left (show (j : ℕ) ≤ n + 2 by omega)]
  split_ifs with h2
  all_goals congr 1; ext; rw [gapSkip_val]; simp only; split_ifs; omega

/-- The simple tangles of a diagram that is given with its rows. -/
def word : {n m : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    FoamCat.Webster.Diagram r s → List (SimpleTangle P Empty)
  | _, _, _, _, .nil _ => []
  | _, _, _, _, .positive r i T =>
    ((List.ofFn r).take i, .cross (r (lo i)) (r (hi i)) true, (List.ofFn r).drop (i + 2)) :: word T
  | _, _, _, _, .negative r i T =>
    ((List.ofFn r).take i, .cross (r (hi i)) (r (lo i)) false, (List.ofFn r).drop (i + 2)) :: word T
  | _, _, _, _, .cup r j _ T =>
    ((List.ofFn r).take j, .cup (r j.castSucc), (List.ofFn r).drop (j + 2)) :: word T
  | _, _, _, _, .cap r j _ T =>
    ((List.ofFn r).take j, .cap (r j.succ), (List.ofFn r).drop (j + 2)) :: word T

variable (bot top : Empty → List (TangleEnd P))

/-- These simple tangles lead from the lower row of the diagram to its upper row. -/
theorem isPath_word {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : FoamCat.Webster.Diagram r s) :
    IsPath TangleEnd.flip bot top (List.ofFn r) (word T) (List.ofFn s) := by
  induction T with
  | nil r => exact rfl
  | positive r i T ih =>
    rw [row_crossing] at ih
    exact ⟨row_eq r i (by omega), ih⟩
  | negative r i T ih =>
    rw [row_eq r i (by omega)] at ih
    exact ⟨row_crossing r i, ih⟩
  | cup r j h T ih =>
    rw [row_eq r j (by omega),
      show r ⟨j + 1, by omega⟩ = TangleEnd.flip (r j.castSucc) from h] at ih
    exact ⟨by simp [row_gapSkip, Layer.dom, Piece.dom, Piece.cup], ih⟩
  | cap r j h T ih =>
    have h' : r j.castSucc = TangleEnd.flip (r j.succ) := by simp [h, TangleEnd.flip]
    rw [row_gapSkip] at ih
    exact ⟨(row_eq r j (by omega)).trans (congrArg (fun x => _ ++ [x, _] ++ _) h'),
      by simpa [Layer.cod, Piece.cod, Piece.cap] using ih⟩

/-- The lower row of a diagram is determined by its simple tangles and its upper row. -/
theorem row_unique {n' m' : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {r' : Fin n' → P × Bool} {s' : Fin m' → P × Bool} (T : FoamCat.Webster.Diagram r s)
    (T' : FoamCat.Webster.Diagram r' s') (hs : List.ofFn s = List.ofFn s')
    (hw : word T = word T') : (⟨n, r⟩ : Σ n, Fin n → P × Bool) = ⟨n', r'⟩ := by
  have h := isPath_word Empty.elim Empty.elim T
  have h' := isPath_word Empty.elim Empty.elim T'
  rw [hw, hs] at h
  refine List.ofFn_inj'.1 ?_
  cases hw' : word T' with
  | nil => rw [hw'] at h h'; exact h.trans h'.symm
  | cons l w => rw [hw'] at h h'; exact h.1.trans h'.1.symm

/-- The place at which a row is cut is determined by the part on the left. -/
theorem place_unique {r : Fin n → E} {c c' : ℕ} (hc : c ≤ n) (hc' : c' ≤ n)
    (h : (List.ofFn r).take c = (List.ofFn r).take c') : c = c' := by
  simpa [hc, hc'] using congrArg List.length h

/-- A diagram is determined by its simple tangles and its upper row. -/
theorem word_injective {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : FoamCat.Webster.Diagram r s) : ∀ {n' m' : ℕ} {r' : Fin n' → P × Bool}
      {s' : Fin m' → P × Bool} (T' : FoamCat.Webster.Diagram r' s'),
        List.ofFn s = List.ofFn s' → word T = word T' → HEq T T' := by
  induction T with
  | nil r =>
    intro n' m' r' s' T' hs hw
    cases T' with
    | nil _ => cases List.ofFn_inj'.1 hs; rfl
    | _ => simp [word] at hw
  | positive r i T ih =>
    intro n' m' r' s' T' hs hw
    cases T' with
    | positive r' i' T' =>
      cases row_unique _ _ hs hw
      cases List.ofFn_inj'.1 hs
      obtain rfl := Fin.ext (place_unique (by omega) (by omega)
        (congrArg Prod.fst (List.cons.inj hw).1))
      rw [eq_of_heq (ih T' hs (List.cons.inj hw).2)]
    | _ => simp [word, Piece.cross, Piece.cup, Piece.cap] at hw
  | negative r i T ih =>
    intro n' m' r' s' T' hs hw
    cases T' with
    | negative r' i' T' =>
      cases row_unique _ _ hs (List.cons.inj hw).2
      cases List.ofFn_inj'.1 hs
      obtain rfl := Fin.ext (place_unique (by omega) (by omega)
        (congrArg Prod.fst (List.cons.inj hw).1))
      rw [eq_of_heq (ih T' hs (List.cons.inj hw).2)]
    | _ => simp [word, Piece.cross, Piece.cup, Piece.cap] at hw
  | cup r j h T ih =>
    intro n' m' r' s' T' hs hw
    cases T' with
    | cup r' j' h' T' =>
      cases row_unique _ _ hs (List.cons.inj hw).2
      cases List.ofFn_inj'.1 hs
      obtain rfl := Fin.ext (place_unique (by omega) (by omega)
        (congrArg Prod.fst (List.cons.inj hw).1))
      rw [eq_of_heq (ih T' hs (List.cons.inj hw).2)]
    | _ => simp [word, Piece.cross, Piece.cup, Piece.cap] at hw
  | cap r j h T ih =>
    intro n' m' r' s' T' hs hw
    cases T' with
    | cap r' j' h' T' =>
      cases row_unique _ _ hs hw
      cases List.ofFn_inj'.1 hs
      obtain rfl := Fin.ext (place_unique (by omega) (by omega)
        (congrArg Prod.fst (List.cons.inj hw).1))
      rw [eq_of_heq (ih T' hs (List.cons.inj hw).2)]
    | _ => simp [word, Piece.cross, Piece.cup, Piece.cap] at hw

/-- The parts of a row around two neighbours. -/
theorem row_parts (r : Fin n → E) {p q : List E} {a b : E} (h : List.ofFn r = p ++ [a, b] ++ q) :
    ∃ hc : p.length + 1 < n, (List.ofFn r).take p.length = p ∧ r ⟨p.length, by omega⟩ = a ∧
      r ⟨p.length + 1, hc⟩ = b ∧ (List.ofFn r).drop (p.length + 2) = q := by
  have hn := congrArg List.length h
  simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_nil] at hn
  have hc : p.length + 1 < n := by omega
  obtain ⟨h1, h2⟩ := List.append_inj (h.symm.trans (row_eq r p.length hc))
    (by simp; omega)
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp; omega)
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨hc, h3.symm, h4.1.symm, h4.2.symm, h2.symm⟩

/-- Every word of simple tangles without coupons comes from a diagram. -/
theorem word_surjective (w : List (SimpleTangle P Empty)) : ∀ {n m : ℕ} (r : Fin n → P × Bool)
    (s : Fin m → P × Bool), IsPath TangleEnd.flip bot top (List.ofFn r) w (List.ofFn s) →
      ∃ T : FoamCat.Webster.Diagram r s, word T = w := by
  induction w with
  | nil =>
    intro n m r s h
    cases List.ofFn_inj'.1 h
    exact ⟨.nil r, rfl⟩
  | cons l w ih =>
    intro n m r s ⟨hr, h⟩
    obtain ⟨p, g | x | x | ⟨a, b, over⟩, q⟩ := l
    · exact g.elim
    · replace hr : List.ofFn r = p ++ [x.flip, x] ++ q := hr
      obtain ⟨hc, h1, h2, h3, h4⟩ := row_parts r hr
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨T, hT⟩ := ih (r ∘ gapSkip ⟨p.length, by omega⟩) s (by
        rw [row_gapSkip, h1, h4]
        simpa [Layer.cod, Piece.cod] using h)
      have h3' : r (Fin.succ ⟨p.length, by omega⟩) = x := h3
      have h2' : r (Fin.castSucc ⟨p.length, by omega⟩) = x.flip := h2
      refine ⟨.cap r ⟨p.length, by omega⟩ ?_ T, ?_⟩
      · rw [h3', h2']
        simp [TangleEnd.flip]
      · rw [word, hT, h1, h4, h3']
        rfl
    · replace hr : List.ofFn r = p ++ [] ++ q := hr
      replace h : IsPath TangleEnd.flip bot top (p ++ [x, x.flip] ++ q) w (List.ofFn s) := h
      have hn : (p ++ [x, x.flip] ++ q).length = n + 2 := by
        have := congrArg List.length hr
        simp only [List.length_ofFn, List.length_append, List.length_cons,
          List.length_nil] at this ⊢
        omega
      obtain ⟨r', hr'⟩ : ∃ r' : Fin (n + 2) → P × Bool, List.ofFn r' = p ++ [x, x.flip] ++ q :=
        hn ▸ ⟨_, List.ofFn_get _⟩
      obtain ⟨hc, h1, h2, h3, h4⟩ := row_parts r' hr'
      obtain ⟨T, hT⟩ := ih r' s (hr' ▸ h)
      have h3' : r' (Fin.succ ⟨p.length, by omega⟩) = x.flip := h3
      have h2' : r' (Fin.castSucc ⟨p.length, by omega⟩) = x := h2
      obtain rfl : r = r' ∘ gapSkip ⟨p.length, by omega⟩ := List.ofFn_injective (by
        rw [row_gapSkip, h1, h4, hr, List.append_nil])
      refine ⟨.cup r' ⟨p.length, by omega⟩ (by rw [h3', h2', TangleEnd.flip]) T, ?_⟩
      rw [word, hT, h1, h4, h2']
      rfl
    · replace hr : List.ofFn r = p ++ [a, b] ++ q := hr
      replace h : IsPath TangleEnd.flip bot top (p ++ [b, a] ++ q) w (List.ofFn s) := h
      obtain ⟨hc, h1, h2, h3, h4⟩ := row_parts r hr
      have h2' : r (lo ⟨p.length, by omega⟩) = a := h2
      have h3' : r (hi ⟨p.length, by omega⟩) = b := h3
      obtain ⟨T, hT⟩ := ih (r ∘ ⇑(crossingPerm ⟨p.length, by omega⟩)⁻¹) s (by
        rw [row_crossing, h1, h4, h2', h3']
        exact h)
      cases over
      · have hr' : List.ofFn (r ∘ ⇑(crossingPerm ⟨p.length, by omega⟩)⁻¹) = p ++ [b, a] ++ q := by
          rw [row_crossing, h1, h4, h2', h3']
        obtain ⟨_, h1, h2, h3, h4⟩ := row_parts _ hr'
        have hs : (r ∘ ⇑(crossingPerm ⟨p.length, by omega⟩)⁻¹) ∘
            ⇑(crossingPerm ⟨p.length, by omega⟩)⁻¹ = r := by
          ext1 k
          simp
        refine hs ▸ ⟨.negative _ ⟨p.length, by omega⟩ T, ?_⟩
        rw [word, hT, h1, h4]
        exact congrArg₂ (fun a b => (p, Piece.cross a b false, q) :: w) h3 h2
      · refine ⟨.positive r ⟨p.length, by omega⟩ T, ?_⟩
        rw [word, hT, h1, h4, h2', h3']
        rfl

/-- **The official diagrams of coloured tangles.**  Without coupons, the sliced diagrams are the
diagrams that list the rows between the slices: taking the simple tangles is a bijection. -/
theorem word_bijective (r : Fin n → P × Bool) (s : Fin m → P × Bool) :
    Function.Bijective fun T : FoamCat.Webster.Diagram r s =>
      (⟨word T, isPath_word bot top T⟩ : SlicedTangle bot top (List.ofFn r) (List.ofFn s)) :=
  ⟨fun T T' h => eq_of_heq (word_injective T T' rfl (congrArg Subtype.val h)),
    fun T => (word_surjective bot top T.1 r s T.2).imp fun _ h => Subtype.ext h⟩

end Webster


section Plain

open Diagram (Elementary IsSliced simpleEnds)
open Diagram.Sliced (IsOrientation orientedRow)

variable {I : Type u} (bot top : Empty → List (TangleEnd I))

/-- The picture of an elementary tangle, without colours and directions. -/
def picture : ElementaryTangle I Empty → Elementary
  | .inr (.inl _) => .max
  | .inr (.inr (.inl _)) => .min
  | .inr (.inr (.inr (_, _, true))) => .crossPos
  | .inr (.inr (.inr (_, _, false))) => .crossNeg

/-- The picture of a simple tangle: vertical strands on both sides of an elementary tangle. -/
def pictureRow (l : SimpleTangle I Empty) : List Elementary :=
  List.replicate l.1.length .id ++ picture l.2.1 :: List.replicate l.2.2.length .id

/-- Vertical strands keep their directions. -/
theorem orientedRow_id (p : List Bool) : orientedRow (List.replicate p.length .id) p p = true := by
  induction p <;> simp_all [List.replicate_succ, orientedRow]

/-- Rows of pieces with fitting directions are placed side by side. -/
theorem orientedRow_append {r r' : List Elementary} {t b t' b' : List Bool}
    (h : orientedRow r t b = true) (h' : orientedRow r' t' b' = true) :
    orientedRow (r ++ r') (t ++ t') (b ++ b') = true := by
  fun_induction orientedRow r t b <;> simp_all [orientedRow]

/-- The directions of the ends of a simple tangle fit its picture. -/
theorem orientedRow_pictureRow (l : SimpleTangle I Empty) :
    orientedRow (pictureRow l) ((l.top top).map Prod.snd) ((l.bottom bot).map Prod.snd) = true := by
  have h : orientedRow [picture l.2.1] ((ElementaryTangle.top top l.2.1).map Prod.snd)
      ((ElementaryTangle.bottom bot l.2.1).map Prod.snd) = true := by
    obtain ⟨p, g | ⟨j, b⟩ | ⟨j, b⟩ | ⟨x, y, _ | _⟩, q⟩ := l
    · exact g.elim
    all_goals simp [picture, orientedRow, ElementaryTangle.top, ElementaryTangle.bottom, Piece.dom,
      Piece.cod, TangleEnd.flip]
  simpa [pictureRow, SimpleTangle.top, SimpleTangle.bottom] using orientedRow_append
    (orientedRow_id (l.1.map Prod.snd)) (orientedRow_append h (orientedRow_id (l.2.2.map Prod.snd)))

/-- An oriented diagram is continued by a row below it. -/
theorem isOrientation_concat {w : List (List Elementary)} {o : List (List Bool)}
    {r : List Elementary} {t b : List Bool} (h : IsOrientation w (o ++ [t]))
    (h' : orientedRow r t b = true) : IsOrientation (w ++ [r]) (o ++ [t, b]) := by
  induction w generalizing o with
  | nil =>
    match o, h with
    | [], _ => exact ⟨h', trivial⟩
    | x :: o, h => cases o <;> exact h.elim
  | cons s w ih =>
    match o, h with
    | [x], h => exact ⟨h.1, ih (o := []) h.2⟩
    | x :: y :: o, h => exact ⟨h.1, ih (o := y :: o) h.2⟩

/-- Directions that fit a row count its ends. -/
theorem simpleEnds_eq {r : List Elementary} {t b : List Bool} (h : orientedRow r t b = true) :
    simpleEnds r true = t.length ∧ simpleEnds r false = b.length := by
  fun_induction orientedRow r t b <;>
    simp_all [simpleEnds, Elementary.ends, add_comm 1, add_comm 2]

/-- A diagram is continued by a row below it. -/
theorem isSliced_concat {w : List (List Elementary)} {r : List Elementary} {t : ℕ}
    (h : IsSliced w (simpleEnds r true) t) : IsSliced (w ++ [r]) (simpleEnds r false) t := by
  induction w generalizing t with
  | nil => exact ⟨h, rfl⟩
  | cons s w ih => exact ⟨h.1, ih h.2⟩

/-- **Diagrams without colours.**  Without coupons the pictures of the simple tangles, from the top
down, form a sliced diagram, and the directions of the ends on the lines between them are an
orientation of it. -/
theorem isSliced {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) :
    IsSliced (T.1.map pictureRow).reverse s.length t.length ∧
      IsOrientation (T.1.map pictureRow).reverse
        ((s :: T.1.map (SimpleTangle.top top)).map (List.map Prod.snd)).reverse := by
  obtain ⟨w, h⟩ := T
  induction w generalizing s with
  | nil => exact ⟨congrArg List.length h, trivial⟩
  | cons l w ih =>
    obtain ⟨hs, h⟩ := h
    obtain rfl : s = l.bottom bot := hs
    obtain ⟨h1, h2⟩ := ih (s := l.top top) h
    have h3 := isOrientation_concat (by simpa using h2) (orientedRow_pictureRow bot top l)
    obtain ⟨ht, hb⟩ := simpleEnds_eq (orientedRow_pictureRow bot top l)
    rw [List.length_map] at ht hb
    have h4 := isSliced_concat (w := (w.map pictureRow).reverse) (ht ▸ h1)
    rw [hb] at h4
    exact ⟨by simpa using h4, by simpa using h3⟩

/-- The closure of the braid of two strands that run upwards and cross `n` times. -/
def closure (n : ℕ) : SlicedTangle (I := Unit) Empty.elim Empty.elim [] [] :=
  ⟨[([], .cup ((), true), []), ([((), true)], .cup ((), true), [((), false)])] ++
    List.replicate n ([], .cross ((), true) ((), true) true, [((), false), ((), false)]) ++
    [([((), true)], .cap ((), false), [((), false)]), ([], .cap ((), false), [])], by
      refine ⟨rfl, rfl, ?_⟩
      induction n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n ih => exact ⟨rfl, ih⟩⟩

/-- Two crossings give the Hopf link, which has two components. -/
theorem components_hopfLink :
    (Diagram.Sliced.leaders ((closure 2).1.map pictureRow).reverse).length = 2 := by
  decide

/-- Three crossings give the trefoil, which has one component. -/
theorem components_trefoil :
    (Diagram.Sliced.leaders ((closure 3).1.map pictureRow).reverse).length = 1 := by
  decide

end Plain

end Published3.SlicedTangleSanity
