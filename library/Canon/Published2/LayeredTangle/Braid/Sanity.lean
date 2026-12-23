/-
Tests for braids in layered tangle diagrams.
-/
import Canon.Published2.LayeredTangle.Braid
import Canon.Published2.Braid.WordMove.Sanity
import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.ExponentSum
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.Published2.LayeredTangle.Isotopy.Sanity

/-!
# Tests for braids in layered tangle diagrams

* The diagram of a braid word runs from the permuted labels to the given ones, has one crossing for
  each letter, and changes by regular isotopy when the word is replaced by another one for the same
  braid.
* The short-circuit closure of a pure braid is a diagram of one strand.  It depends on the braid
  only, it does not change when two unbraided strands are added on the right, and so it is defined
  on the union of the pure braid groups, like the closure in space.  The closure of the trivial
  braid is a straight strand.
* `P'_k`-equivalence: isotopic diagrams are equivalent, the relation is symmetric and becomes finer
  with `k`, and for `k = 1` crossings may be changed.  For `k = 2` the linking numbers are kept, so
  the Hopf link is not equivalent to two separate rings.
-/

namespace Published2.LayeredTangle.BraidSanity

open Diagram.Layered Diagram.Layered.Piece _root_.Braid
open Diagram.Layered.RegularIsotopySanity (isPath_append isPath_map_whisker isPath_unique total
  total_append)
open Published2.Braid (IsWordMove)
open Published2.Braid.WordMoveSanity (mk_eq_mk mk_eq_mk_iff)

universe u

variable {Λ : Type u} {n : ℕ}

/-- The labels of `n` strands, cut at two neighbouring ones. -/
theorem ofFn_eq (t : Fin n → Λ) (i : Fin (n - 1)) :
    List.ofFn t = (List.ofFn t).take i ++ [t ⟨i, by omega⟩, t ⟨i + 1, by omega⟩] ++
      (List.ofFn t).drop (i + 2) := by
  have h1 : (List.ofFn t).drop i = t ⟨i, by omega⟩ :: (List.ofFn t).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  have h2 : (List.ofFn t).drop (i + 1) = t ⟨i + 1, by omega⟩ :: (List.ofFn t).drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  conv_lhs => rw [← List.take_append_drop i (List.ofFn t), h1, h2]
  simp

theorem take_adjSwap (t : Fin n → Λ) (i : Fin (n - 1)) {m : ℕ} (hm : m ≤ i) :
    (List.ofFn (t ∘ BraidGroup.adjSwap n i)).take m = (List.ofFn t).take m := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
  congr 1
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff] at * <;> omega

theorem drop_adjSwap (t : Fin n → Λ) (i : Fin (n - 1)) {m : ℕ} (hm : i + 2 ≤ m) :
    (List.ofFn (t ∘ BraidGroup.adjSwap n i)).drop m = (List.ofFn t).drop m := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
  congr 1
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff] at * <;> omega

/-- The labels below a crossing. -/
theorem ofFn_adjSwap (t : Fin n → Λ) (i : Fin (n - 1)) :
    List.ofFn (t ∘ BraidGroup.adjSwap n i) =
      (List.ofFn t).take i ++ [t ⟨i + 1, by omega⟩, t ⟨i, by omega⟩] ++
        (List.ofFn t).drop (i + 2) := by
  rw [ofFn_eq (t ∘ BraidGroup.adjSwap n i) i, take_adjSwap t i le_rfl, drop_adjSwap t i le_rfl]
  simp [BraidGroup.adjSwap]

/-- The permutation of a word, letter by letter. -/
theorem toPerm_cons (i : Fin (n - 1)) (b : Bool) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk ((i, b) :: w))) =
      BraidGroup.adjSwap n i * BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) := by
  have h : FreeGroup.mk ((i, b) :: w) = FreeGroup.mk [(i, b)] * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk]
    rfl
  rw [h, map_mul, map_mul]
  congr 1
  cases b
  · have : (FreeGroup.mk [(i, false)]) = (FreeGroup.of i)⁻¹ := rfl
    rw [this, map_inv, map_inv]
    exact (congrArg _ (BraidGroup.toPerm_σ i)).trans (Equiv.swap_inv _ _)
  · exact BraidGroup.toPerm_σ i

theorem braid_append (t : Fin n → Λ) (w w' : List (Fin (n - 1) × Bool)) :
    braid t (w ++ w') =
      braid (t ∘ BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) w' ++ braid t w := by
  induction w generalizing t with
  | nil => simp [braid, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [toPerm_cons, List.cons_append, braid, ih, braid]
    simp only [List.append_assoc]
    rfl

/-- The strands of a braid diagram: their labels at the bottom are those at the top, permuted. -/
theorem isPath_braid (τ : Λ → Λ) (t : Fin n → Λ) (w : List (Fin (n - 1) × Bool)) :
    IsPath τ PEmpty.elim PEmpty.elim
      (List.ofFn (t ∘ BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))) (braid t w)
      (List.ofFn t) := by
  induction w generalizing t with
  | nil => simp [braid, ← FreeGroup.one_eq_mk, IsPath]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [toPerm_cons, braid]
    exact (isPath_append τ _ _).2
      ⟨_, ih (t ∘ BraidGroup.adjSwap n i), ofFn_adjSwap t i, (ofFn_eq t i).symm⟩

theorem drop_ofFn (t : Fin n → Λ) {m : ℕ} (hm : m < n) :
    (List.ofFn t).drop m = t ⟨m, hm⟩ :: (List.ofFn t).drop (m + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hm)]
  simp

theorem take_ofFn (t : Fin n → Λ) {m : ℕ} (hm : m < n) :
    (List.ofFn t).take (m + 1) = (List.ofFn t).take m ++ [t ⟨m, hm⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hm)]
  simp

theorem adjSwap_left {i : ℕ} (hi : i < n - 1) :
    BraidGroup.adjSwap n ⟨i, hi⟩ ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

theorem adjSwap_right {i : ℕ} (hi : i < n - 1) :
    BraidGroup.adjSwap n ⟨i, hi⟩ ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ :=
  Equiv.swap_apply_right _ _

theorem adjSwap_ne {i k : ℕ} (hi : i < n - 1) (hk : k < n) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    BraidGroup.adjSwap n ⟨i, hi⟩ ⟨k, hk⟩ = ⟨k, hk⟩ :=
  Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff]) (by simpa [Fin.ext_iff])

/-- The moves of words, read in diagrams. -/
theorem move_of_isWordMove (τ : Λ → Λ) (t : Fin n → Λ) {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    ∃ (p q : List Λ) (M M' : List (Layer Λ PEmpty.{1})), Move τ PEmpty.elim PEmpty.elim M M' ∧
      braid t [(i, true), (j, true), (i, true)] = M.map (Layer.whisker p q) ∧
      braid t [(j, true), (i, true), (j, true)] = M'.map (Layer.whisker p q) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain rfl : i + 1 = j := h
  have e1 := adjSwap_left hi
  have e2 := adjSwap_right hi
  have e3 := adjSwap_ne (k := i + 1 + 1) hi (by omega) (by omega) (by omega)
  have f1 := adjSwap_left hj
  have f2 := adjSwap_right hj
  have f3 := adjSwap_ne (k := i) hj (by omega) (by omega) (by omega)
  refine ⟨(List.ofFn t).take i, (List.ofFn t).drop (i + 3), _, _,
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t ⟨i + 2, by omega⟩, t ⟨i + 1, by omega⟩,
      t ⟨i, by omega⟩, true, rfl, rfl⟩)))))), ?_, ?_⟩
  · simp only [braid, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Layer.whisker,
      Function.comp_apply, e1, e2, e3, f1, f3, List.append_nil]
    rw [take_adjSwap _ ⟨i + 1, hj⟩ i.le_succ, take_adjSwap t ⟨i, hi⟩ le_rfl,
      drop_ofFn ((t ∘ _) ∘ _) (m := i + 2) (by omega), drop_adjSwap _ ⟨i + 1, hj⟩ le_rfl,
      drop_adjSwap t ⟨i, hi⟩ (i + 2).le_succ, take_ofFn (t ∘ _) (m := i) (by omega),
      take_adjSwap t ⟨i, hi⟩ le_rfl, drop_ofFn t (m := i + 2) (by omega)]
    simp [e1, e2, f2]
  · simp only [braid, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Layer.whisker,
      Function.comp_apply, e2, e3, f1, f2, f3, List.append_nil]
    rw [take_ofFn ((t ∘ _) ∘ _) (m := i) (by omega), take_adjSwap _ ⟨i, hi⟩ le_rfl,
      take_adjSwap t ⟨i + 1, hj⟩ i.le_succ, drop_adjSwap _ ⟨i, hi⟩ (i + 2).le_succ,
      drop_adjSwap t ⟨i + 1, hj⟩ le_rfl, drop_ofFn (t ∘ _) (m := i + 2) (by omega),
      drop_adjSwap t ⟨i + 1, hj⟩ le_rfl, take_ofFn t (m := i) (by omega)]
    simp [e1, f1, f2]

theorem drop_mid {L P Q : List Λ} {a b : Λ} {k m : ℕ} (h : L = P.take (k + m) ++ [a, b] ++ Q)
    (hP : k + m ≤ P.length) : L.drop k = (P.drop k).take m ++ [a, b] ++ Q := by
  rw [h, List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.drop_take,
    Nat.add_sub_cancel_left, List.append_assoc]

theorem take_mid {L P Q : List Λ} {a b : Λ} {k m : ℕ} (h : L = P ++ [a, b] ++ Q)
    (hP : P.length = k) : L.take (k + 2 + m) = P ++ ([a, b] ++ Q.take m) := by
  subst hP
  rw [h, List.append_assoc, add_assoc, List.take_length_add_append, add_comm 2]
  rfl

/-- Two letters far apart, read in diagrams. -/
theorem move_of_far (τ : Λ → Λ) (t : Fin n → Λ) {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    ∃ (p q : List Λ) (M M' : List (Layer Λ PEmpty.{1})), Move τ PEmpty.elim PEmpty.elim M M' ∧
      braid t [(j, true), (i, true)] = M.map (Layer.whisker p q) ∧
      braid t [(i, true), (j, true)] = M'.map (Layer.whisker p q) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨m, rfl⟩ : ∃ m, j = i + 2 + m := ⟨j - (i + 2), by simp at h; omega⟩
  have e1 := adjSwap_ne (k := i + 2 + m) hi (by omega) (by omega) (by omega)
  have e2 := adjSwap_ne (k := i + 2 + m + 1) hi (by omega) (by omega) (by omega)
  have f1 := adjSwap_ne (k := i) hj (by omega) (by omega) (by omega)
  have f2 := adjSwap_ne (k := i + 1) hj (by omega) (by omega) (by omega)
  refine ⟨(List.ofFn t).take i, (List.ofFn t).drop (i + 2 + m + 2), _, _,
    .inl ⟨cross (t ⟨i + 1, by omega⟩) (t ⟨i, by omega⟩) true,
      cross (t ⟨i + 2 + m + 1, by omega⟩) (t ⟨i + 2 + m, by omega⟩) true,
      ((List.ofFn t).drop (i + 2)).take m, rfl, rfl⟩, ?_, ?_⟩
  · simp only [braid, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Layer.whisker,
      Function.comp_apply, f1, f2, List.append_nil]
    rw [take_adjSwap t ⟨i + 2 + m, hj⟩ (show i ≤ i + 2 + m by omega),
      drop_mid (ofFn_adjSwap t ⟨i + 2 + m, hj⟩) (by simp; omega),
      take_mid (ofFn_eq t ⟨i, hi⟩) (by simp; omega)]
    rfl
  · simp only [braid, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Layer.whisker,
      Function.comp_apply, e1, e2, List.append_nil]
    have hd := drop_mid (ofFn_eq t ⟨i + 2 + m, hj⟩) (by simp; omega)
    rw [drop_adjSwap t ⟨i, hi⟩ (show i + 2 ≤ i + 2 + m + 2 by omega),
      take_mid (ofFn_adjSwap t ⟨i, hi⟩) (by simp; omega)]
    generalize ((List.ofFn t).drop (i + 2)).take m = R at hd ⊢
    rw [hd]
    rfl

/-- A move inside a word is a step of regular isotopy. -/
theorem step_of_move {τ : Λ → Λ} (t : Fin n → Λ) (u v : List (Fin (n - 1) × Bool))
    {m m' : List (Fin (n - 1) × Bool)}
    (hm : BraidGroup.mk n (FreeGroup.mk (u ++ m)) = BraidGroup.mk n (FreeGroup.mk (u ++ m')))
    (h : ∀ t : Fin n → Λ, ∃ (p q : List Λ) (M M' : List (Layer Λ PEmpty.{1})),
      Move τ PEmpty.elim PEmpty.elim M M' ∧ braid t m = M.map (Layer.whisker p q) ∧
        braid t m' = M'.map (Layer.whisker p q)) :
    Step τ PEmpty.elim PEmpty.elim (braid t (u ++ m ++ v)) (braid t (u ++ m' ++ v)) := by
  obtain ⟨p, q, M, M', hM, h1, h2⟩ :=
    h (t ∘ BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk u)))
  refine ⟨braid (t ∘ BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (u ++ m)))) v, braid t u,
    M, M', p, q, hM, ?_, ?_⟩
  · rw [braid_append, braid_append, h1, List.append_assoc]
  · rw [braid_append, braid_append, h2, List.append_assoc, hm]

/-- Words that differ by one move have diagrams that differ by one step of regular isotopy. -/
theorem step_of_isWordMove (τ : Λ → Λ) (t : Fin n → Λ) {w w' : List (Fin (n - 1) × Bool)}
    (h : IsWordMove w w') :
    Step τ PEmpty.elim PEmpty.elim (braid t w) (braid t w') ∨
      Step τ PEmpty.elim PEmpty.elim (braid t w') (braid t w) := by
  cases h with
  | cancel u v i b =>
    refine .inl ?_
    have hm := mk_eq_mk (IsWordMove.cancel u [] i b)
    rw [List.append_nil, List.append_nil] at hm
    have := step_of_move (τ := τ) t u v (m := [(i, b), (i, !b)]) (m' := [])
      (by rwa [List.append_nil]) fun t => ?_
    · rwa [List.append_nil] at this
    · refine ⟨(List.ofFn t).take i, (List.ofFn t).drop (i + 2), _, _,
        .inr (.inr (.inr (.inr (.inr (.inl ⟨t ⟨i, by omega⟩, t ⟨i + 1, by omega⟩, !b, rfl,
          rfl⟩))))), ?_, rfl⟩
      have e1 := adjSwap_left i.2
      have e2 := adjSwap_right i.2
      simp only [Fin.eta] at e1 e2
      simp [braid, Layer.whisker, e1, e2, take_adjSwap t i le_rfl, drop_adjSwap t i le_rfl]
  | exchange u v h =>
    have hm := mk_eq_mk (IsWordMove.exchange u [] h)
    rw [List.append_nil, List.append_nil] at hm
    exact .inr (step_of_move t u v hm.symm fun t => move_of_far τ t h)
  | braid u v h =>
    have hm := mk_eq_mk (IsWordMove.braid u [] h)
    rw [List.append_nil, List.append_nil] at hm
    exact .inl (step_of_move t u v hm fun t => move_of_isWordMove τ t h)

theorem isPath_left_unique {τ : Λ → Λ} : ∀ {A : List (Layer Λ PEmpty.{1})} {u u' v : List Λ},
    IsPath τ PEmpty.elim PEmpty.elim u A v → IsPath τ PEmpty.elim PEmpty.elim u' A v → u = u'
  | [], _, _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: _, _, _, _, h, h' => h.1.trans h'.1.symm

/-- The diagrams of two words for one braid are regularly isotopic. -/
theorem regularIsotopic_of_mk_eq {τ : Λ → Λ} {t : Fin n → Λ} {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) {u : List Λ}
    (hw : IsPath τ PEmpty.elim PEmpty.elim u (braid t w) (List.ofFn t))
    (hw' : IsPath τ PEmpty.elim PEmpty.elim u (braid t w') (List.ofFn t)) :
    RegularIsotopic ⟨braid t w, hw⟩ ⟨braid t w', hw'⟩ := by
  have h' := mk_eq_mk_iff.1 h
  clear h
  induction h' with
  | rel x y h =>
    exact (step_of_isWordMove τ t h).elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h)
  | refl => exact .refl _
  | symm x y _ ih => exact .symm _ _ (ih hw' hw)
  | trans x y z hxy _ ih ih' =>
    have hy : IsPath τ PEmpty.elim PEmpty.elim u (braid t y) (List.ofFn t) := by
      rw [isPath_left_unique hw (isPath_braid τ t x),
        mk_eq_mk_iff.2 hxy]
      exact isPath_braid τ t y
    exact .trans _ _ _ (ih hw hy) (ih' hy hw')

/-- Isotopy of a part of a diagram. -/
theorem regularIsotopic_append {τ : Λ → Λ} {u v u' v' : List Λ} {A B : List (Layer Λ PEmpty.{1})}
    (hA : IsPath τ PEmpty.elim PEmpty.elim u' A u) (hB : IsPath τ PEmpty.elim PEmpty.elim v B v')
    {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u ls v}}
    (h : RegularIsotopic D D')
    {E E' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim u' ls v'}}
    (hE : E.1 = A ++ D.1 ++ B) (hE' : E'.1 = A ++ D'.1 ++ B) : RegularIsotopic E E' := by
  induction h generalizing E E' with
  | rel D D' h =>
    obtain ⟨B', C', M, M', p, q, hM, h1, h2⟩ := h
    exact .rel _ _ ⟨A ++ B', C' ++ B, M, M', p, q, hM, by simp [hE, h1], by simp [hE', h2]⟩
  | refl => exact Subtype.ext (hE.trans hE'.symm) ▸ .refl _
  | symm D D' _ ih => exact .symm _ _ (ih hE' hE)
  | trans D F D' _ _ ih ih' =>
    have hF : IsPath τ PEmpty.elim PEmpty.elim u' (A ++ F.1 ++ B) v' :=
      (isPath_append τ _ _).2 ⟨v, (isPath_append τ _ _).2 ⟨u, hA, F.2⟩, hB⟩
    exact .trans _ ⟨_, hF⟩ _ (ih hE rfl) (ih' rfl hE')

/-- Example.  One crossing of the last two of three strands. -/
theorem braid_singleton : braid ![0, 1, 2] [(1, true)] = [([0], cross 2 1 true, [])] :=
  rfl

/-- The diagram has one crossing for each letter. -/
theorem length_braid (t : Fin n → Λ) (w : List (Fin (n - 1) × Bool)) :
    (braid t w).length = w.length := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => simp [braid, ih]

section ShortCircuit

variable {τ : Λ → Λ} {x : Λ} {k : ℕ}

/-- The labels of the strands of a short-circuit closure alternate. -/
theorem ofFn_alternate (τ : Λ → Λ) (x : Λ) (k : ℕ) :
    List.ofFn (fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) =
      x :: (List.replicate k [τ x, x]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change List.ofFn (n := 2 * k + 1 + 1 + 1) _ = _
    rw [List.ofFn_succ, List.ofFn_succ, List.replicate_succ, List.flatten_cons]
    simp only [Fin.val_succ, Fin.val_zero, Nat.even_add_one, not_not, Even.zero, not_true, if_true,
      if_false]
    exact congrArg (fun l => x :: τ x :: l) ih

/-- The cups below the braid. -/
theorem isPath_cups (τ : Λ → Λ) (x : Λ) (k : ℕ) : IsPath τ PEmpty.elim PEmpty.elim [x]
    ((List.range k).map fun j => ([], cup x, x :: (List.replicate j [τ x, x]).flatten))
    (List.ofFn fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) := by
  rw [ofFn_alternate]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    exact (isPath_append τ _ _).2 ⟨_, ih, rfl, rfl⟩

/-- The caps above the braid. -/
theorem isPath_caps (τ : Λ → Λ) (x : Λ) (k : ℕ) :
    IsPath τ PEmpty.elim PEmpty.elim
      (List.ofFn fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x)
      ((List.range k).reverse.map fun j => ([x], cap x, (List.replicate j [τ x, x]).flatten))
      [x] := by
  rw [ofFn_alternate]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    exact ⟨rfl, ih⟩

/-- The strands of the braid that is closed. -/
theorem isPath_middle {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1)) :
    IsPath τ PEmpty.elim PEmpty.elim
      (List.ofFn fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x)
      (braid (fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) w)
      (List.ofFn fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) := by
  have h := isPath_braid τ (fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) w
  rwa [PureBraidGroup.mem_iff.1 hw] at h

/-- The closure of a pure braid is a diagram of one long strand. -/
theorem isPath_shortCircuit {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1)) :
    IsPath τ PEmpty.elim PEmpty.elim [x] (shortCircuit τ x w) [x] :=
  (isPath_append τ _ _).2 ⟨_, (isPath_append τ _ _).2 ⟨_, isPath_cups τ x k, isPath_middle hw⟩,
    isPath_caps τ x k⟩

/-- The closure depends on the braid only. -/
theorem regularIsotopic_shortCircuit {w w' : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    (hw' : BraidGroup.mk _ (FreeGroup.mk w') ∈ PureBraidGroup (2 * k + 1))
    (h : BraidGroup.mk _ (FreeGroup.mk w) = BraidGroup.mk _ (FreeGroup.mk w')) :
    RegularIsotopic (τ := τ) ⟨shortCircuit τ x w, isPath_shortCircuit hw⟩
      ⟨shortCircuit τ x w', isPath_shortCircuit hw'⟩ :=
  regularIsotopic_append (isPath_cups τ x k) (isPath_caps τ x k)
    (regularIsotopic_of_mk_eq h (isPath_middle hw) (isPath_middle hw')) rfl rfl

/-- A cap on the right is moved down past a diagram. -/
theorem regularIsotopic_cap {u v : List Λ} {S : List (Layer Λ PEmpty.{1})}
    (hS : IsPath τ PEmpty.elim PEmpty.elim u S v)
    (h : IsPath τ PEmpty.elim PEmpty.elim (u ++ [τ x, x])
      (S.map (Layer.whisker [] [τ x, x]) ++ [(v, cap x, [])]) v)
    (h' : IsPath τ PEmpty.elim PEmpty.elim (u ++ [τ x, x]) ((u, cap x, []) :: S) v) :
    RegularIsotopic ⟨_, h⟩ ⟨_, h'⟩ := by
  induction S generalizing u with
  | nil =>
    obtain rfl : u = v := hS
    exact .refl _
  | cons l S ih =>
    obtain ⟨rfl, hS⟩ := hS
    have hv : IsPath τ PEmpty.elim PEmpty.elim (l.cod τ PEmpty.elim ++ [τ x, x])
      (S.map (Layer.whisker [] [τ x, x]) ++ [(v, cap x, [])]) v :=
      (isPath_append τ _ _).2
        ⟨v ++ [τ x, x], by simpa using isPath_map_whisker τ _ _ [] [τ x, x] hS,
          by simp [IsPath, Layer.dom, Layer.cod, cap, Piece.dom, Piece.cod]⟩
    have hv' : IsPath τ PEmpty.elim PEmpty.elim (l.cod τ PEmpty.elim ++ [τ x, x])
      ((l.cod τ PEmpty.elim, cap x, []) :: S) v :=
      ⟨by simp [Layer.dom, cap, Piece.dom], by simpa [Layer.cod, cap, Piece.cod] using hS⟩
    have hm : IsPath τ PEmpty.elim PEmpty.elim (l.dom τ PEmpty.elim ++ [τ x, x])
        ([l.whisker [] [τ x, x]] ++ ((l.cod τ PEmpty.elim, cap x, []) :: S) ++ []) v :=
      (isPath_append τ _ _).2 ⟨v, (isPath_append τ _ _).2 ⟨_,
        by simpa using isPath_map_whisker τ _ _ [] [τ x, x] (ls := [l]) ⟨rfl, rfl⟩, hv'⟩, rfl⟩
    refine .trans _ ⟨_, hm⟩ _ ?_ (.rel _ _ ⟨[], S, _, _, l.1, [], .inl ⟨l.2.1, cap x, l.2.2, rfl,
      rfl⟩, by simp [Layer.whisker, Layer.cod, cap, Piece.dom],
      by simp [Layer.whisker, Layer.dom, cap, Piece.cod]⟩)
    exact regularIsotopic_append (A := [l.whisker [] [τ x, x]]) (B := [])
      (by simpa using isPath_map_whisker τ _ _ [] [τ x, x] (ls := [l]) ⟨rfl, rfl⟩) (Eq.refl v)
      (ih hS hv hv') (by simp) (by simp)

/-- Two more strands beside a braid. -/
theorem braid_widen {n m : ℕ} (hnm : n ≤ m) {t : Fin n → Λ} {t' : Fin m → Λ} {q : List Λ}
    (h : List.ofFn t' = List.ofFn t ++ q) (w : List (Fin (n - 1) × Bool)) :
    braid t' (w.map (Prod.map (Fin.castLE (Nat.sub_le_sub_right hnm 1)) id)) =
      (braid t w).map (Layer.whisker [] q) := by
  induction w generalizing t t' with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    have ht : ∀ (k : ℕ) (hk : k < n), t' ⟨k, by omega⟩ = t ⟨k, hk⟩ := fun k hk => by
      have := congrArg (fun l => l[k]?) h
      simpa [List.getElem?_append, hk, hk.trans_le hnm] using this
    have h1 : (List.ofFn t').take i = (List.ofFn t).take i := by
      rw [h, List.take_append_of_le_length (by simp; omega)]
    have h2 : (List.ofFn t').drop (i + 2) = (List.ofFn t).drop (i + 2) ++ q := by
      rw [h, List.drop_append_of_le_length (by simp; omega)]
    have h' : List.ofFn (t' ∘ BraidGroup.adjSwap m (Fin.castLE (Nat.sub_le_sub_right hnm 1) i)) =
        List.ofFn (t ∘ BraidGroup.adjSwap n i) ++ q := by
      rw [ofFn_adjSwap, ofFn_adjSwap]
      simp only [Fin.val_castLE, h1, h2, ht i (by omega), ht (i + 1) (by omega), List.append_assoc]
    rw [List.map_cons, Prod.map, braid, ih h', braid, List.map_append]
    simp only [Fin.val_castLE, h1, h2, ht i (by omega), ht (i + 1) (by omega), Layer.whisker,
      List.map_cons, List.map_nil, List.nil_append, id]

/-- The closure is compatible with stabilisation: two unbraided strands on the right of the braid do
not matter. -/
theorem regularIsotopic_stabilisation {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    (h : IsPath τ PEmpty.elim PEmpty.elim [x] (shortCircuit (k := k + 1) τ x
      (w.map (Prod.map (Fin.castLE (by omega)) id))) [x]) :
    RegularIsotopic ⟨_, h⟩ ⟨shortCircuit τ x w, isPath_shortCircuit hw⟩ := by
  have hf : ∀ j, (List.replicate (j + 1) [τ x, x]).flatten =
      (List.replicate j [τ x, x]).flatten ++ [τ x, x] := fun j => by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hE : shortCircuit (k := k + 1) τ x (w.map (Prod.map (Fin.castLE (by omega)) id)) =
      ([], cup x, [x]) :: ((shortCircuit τ x w).map (Layer.whisker [] [τ x, x]) ++
        [([x], cap x, [])]) := by
    rw [shortCircuit, braid_widen (t := fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x)
      (by omega) (by rw [ofFn_alternate, ofFn_alternate, hf]; rfl), List.range_succ_eq_map]
    simp [shortCircuit, Layer.whisker, hf, Function.comp_def]
  have hS := isPath_shortCircuit (τ := τ) (x := x) hw
  have h1 : IsPath τ PEmpty.elim PEmpty.elim ([x] ++ [τ x, x])
      ((shortCircuit τ x w).map (Layer.whisker [] [τ x, x]) ++ [([x], cap x, [])]) [x] :=
    (isPath_append τ _ _).2
      ⟨[x] ++ [τ x, x], by simpa using isPath_map_whisker τ _ _ [] [τ x, x] hS, rfl, rfl⟩
  have h2 : IsPath τ PEmpty.elim PEmpty.elim ([x] ++ [τ x, x])
      (([x], cap x, []) :: shortCircuit τ x w) [x] := ⟨rfl, hS⟩
  refine .trans _ ⟨([], cup x, [x]) :: ([x], cap x, []) :: shortCircuit τ x w, rfl, h2⟩ _
    (regularIsotopic_append (A := [([], cup x, [x])]) (B := []) ⟨rfl, rfl⟩ (Eq.refl [x])
      (regularIsotopic_cap hS h1 h2) (by simp [hE]) (by simp))
    (.rel _ _ ⟨[], shortCircuit τ x w, _, _, [], [], .inr (.inl ⟨x, rfl, rfl⟩),
      by simp [Layer.whisker], by simp⟩)

/-- Example.  The closure of the trivial braid is the straight strand. -/
theorem regularIsotopic_shortCircuit_nil (k : ℕ)
    (h : IsPath τ PEmpty.elim PEmpty.elim [x] (shortCircuit (k := k) τ x []) [x]) :
    RegularIsotopic ⟨_, h⟩ ⟨[], rfl⟩ := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have h1 : BraidGroup.mk (2 * k + 1) (FreeGroup.mk []) ∈ PureBraidGroup (2 * k + 1) := by
      rw [← FreeGroup.one_eq_mk, map_one]
      exact one_mem _
    exact .trans _ _ _ (regularIsotopic_stabilisation h1 h) (ih _)

/-- Every braid with straight strands added has a word with the same closure. -/
theorem exists_word_stabiliseLE {i j : ℕ} (h : i ≤ j) {w : List (Fin (2 * i + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * i + 1)) :
    ∃ (v : List (Fin (2 * j + 1 - 1) × Bool))
      (hv : BraidGroup.mk _ (FreeGroup.mk v) ∈ PureBraidGroup (2 * j + 1)),
      InfinitePureBraidGroup.stabiliseLE h ⟨_, hw⟩ = ⟨_, hv⟩ ∧
        RegularIsotopic (τ := τ) ⟨shortCircuit τ x v, isPath_shortCircuit hv⟩
          ⟨shortCircuit τ x w, isPath_shortCircuit hw⟩ := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨w, hw, by simp [InfinitePureBraidGroup.stabiliseLE], .refl _⟩
  | succ j h ih =>
    obtain ⟨v, hv, h1, h2⟩ := ih
    have h3 : InfinitePureBraidGroup.stabilise j ⟨_, hv⟩ = BraidGroup.mk (2 * (j + 1) + 1)
        (FreeGroup.mk (v.map (Prod.map (Fin.castLE (by omega)) id))) := by
      change BraidGroup.inclSucc (2 * j + 1 + 1) (BraidGroup.inclSucc (2 * j + 1)
        (BraidGroup.mk _ (FreeGroup.mk v))) = _
      rw [BraidGroup.inclSucc_mk, BraidGroup.inclSucc_mk, FreeGroup.map.mk, FreeGroup.map.mk,
        List.map_map]
      rfl
    have h4 : InfinitePureBraidGroup.stabiliseLE (Nat.le_succ_of_le h) ⟨_, hw⟩ =
        InfinitePureBraidGroup.stabilise j ⟨_, hv⟩ := by
      rw [← h1, InfinitePureBraidGroup.stabiliseLE, Nat.leRec_succ _ _ h]
      rfl
    have hv' := h3 ▸ (InfinitePureBraidGroup.stabilise j ⟨_, hv⟩).2
    exact ⟨_, hv', h4.trans (Subtype.ext h3),
      .trans _ _ _ (regularIsotopic_stabilisation hv (isPath_shortCircuit hv')) h2⟩

/-- The closure is defined on the union `P_∞` of the pure braid groups on an odd number of strands,
like the closures in space of `Braid.IsShortCircuitClosure`: words for the same element have
regularly isotopic closures. -/
theorem regularIsotopic_shortCircuit_of_eq {i j : ℕ} {w : List (Fin (2 * i + 1 - 1) × Bool)}
    {v : List (Fin (2 * j + 1 - 1) × Bool)}
    (hw : BraidGroup.mk _ (FreeGroup.mk w) ∈ PureBraidGroup (2 * i + 1))
    (hv : BraidGroup.mk _ (FreeGroup.mk v) ∈ PureBraidGroup (2 * j + 1))
    (h : InfinitePureBraidGroup.of i ⟨_, hw⟩ = InfinitePureBraidGroup.of j ⟨_, hv⟩) :
    RegularIsotopic (τ := τ) ⟨shortCircuit τ x w, isPath_shortCircuit hw⟩
      ⟨shortCircuit τ x v, isPath_shortCircuit hv⟩ := by
  obtain ⟨m, hi, hj, hm⟩ := Quotient.exact h
  obtain ⟨w', hw', h1, h2⟩ := exists_word_stabiliseLE (τ := τ) (x := x) hi hw
  obtain ⟨v', hv', h3, h4⟩ := exists_word_stabiliseLE (τ := τ) (x := x) hj hv
  exact .trans _ _ _ (.symm _ _ h2) (.trans _ _ _ (regularIsotopic_shortCircuit hw' hv'
    (congrArg Subtype.val (h1.symm.trans (hm.trans h3)))) h4)

end ShortCircuit

section Stanford

open IsotopySanity

variable {τ : Λ → Λ}
  {D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] ls []}}

/-- The diagram of a pure braid keeps the labels of the strands. -/
theorem isPath_braid_of_pure (τ : Λ → Λ) (t : Fin n → Λ) {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n) :
    IsPath τ PEmpty.elim PEmpty.elim (List.ofFn t) (braid t w) (List.ofFn t) := by
  simpa [PureBraidGroup.mem_iff.1 hw] using isPath_braid τ t w

/-- Pure braids are put on top of each other. -/
theorem braid_append_of_pure (t : Fin n → Λ) {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n) :
    braid t (w ++ w') = braid t w' ++ braid t w := by
  simp [braid_append, PureBraidGroup.mem_iff.1 hw]

theorem mk_invRev (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (FreeGroup.invRev w)) =
      (BraidGroup.mk n (FreeGroup.mk w))⁻¹ := by
  rw [← FreeGroup.inv_mk, map_inv]

theorem mk_append (w w' : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (w ++ w')) =
      BraidGroup.mk n (FreeGroup.mk w) * BraidGroup.mk n (FreeGroup.mk w') := by
  rw [← FreeGroup.mul_mk, map_mul]

/-- A braid of a later term is also a braid of each term before it. -/
theorem pEquivalent_of_le {k l : ℕ} (hkl : k ≤ l) (h : PEquivalent l D D') :
    PEquivalent k D D' := by
  obtain ⟨E, E', n, t, w, A, B, hE, hE', hw, h⟩ := h
  exact ⟨E, E', n, t, w, A, B, hE, hE',
    Subgroup.lowerCentralSeries_antitone _ (Nat.sub_le_sub_right hkl 1) hw, h⟩

/-- Isotopic diagrams are equivalent: the braid may be trivial. -/
theorem pEquivalent_of_isIsotopic (k : ℕ) (h : IsIsotopic D D') : PEquivalent k D D' := by
  refine ⟨D, D, 0, Fin.elim0, [], D.1, [], .refl _, .symm _ _ h, ?_, D.2, by simp, by simp [braid]⟩
  rw [← FreeGroup.one_eq_mk, map_one]
  exact one_mem _

/-- The equivalence is symmetric: the inverse braid takes the braid away. -/
theorem pEquivalent_symm {k : ℕ} (h : PEquivalent k D D') : PEquivalent k D' D := by
  obtain ⟨E, E', n, t, w, A, B, hE, hE', hw, hA, h, h'⟩ := h
  have hi := mk_invRev w ▸ inv_mem hw
  have hp := Subgroup.lowerCentralSeries_le_self _ _ hw
  have hp' := Subgroup.lowerCentralSeries_le_self _ _ hi
  have hAw := (isPath_append τ _ _).2 ⟨_, hA, isPath_braid_of_pure τ t hp⟩
  have hAi := (isPath_append τ _ _).2 ⟨_, hAw, isPath_braid_of_pure τ t hp'⟩
  have hB : IsPath τ PEmpty.elim PEmpty.elim (List.ofFn t) B [] := by
    obtain ⟨a, h1, h2⟩ := (isPath_append τ _ _).1 (h ▸ E.2)
    rwa [isPath_unique τ _ _ hA h1]
  refine ⟨E', ⟨_, (isPath_append τ _ _).2 ⟨_, hAi, hB⟩⟩, n, t, FreeGroup.invRev w, _, B, hE',
    .trans _ _ _ hE (isIsotopic_of_regularIsotopic ?_), hi, hAw, h', rfl⟩
  have h1 : BraidGroup.mk n (FreeGroup.mk (FreeGroup.invRev w ++ w)) =
      BraidGroup.mk n (FreeGroup.mk []) := by
    rw [mk_append, mk_invRev, inv_mul_cancel, ← FreeGroup.one_eq_mk, map_one]
  exact regularIsotopic_append hA hB (regularIsotopic_of_mk_eq h1.symm rfl
    (isPath_braid_of_pure τ t (by rw [mk_append]; exact mul_mem hp' hp)))
    (by simp [h, braid]) (by simp [braid_append_of_pure t hp'])

/-- The diagram of the square of a generator: the strands cross twice. -/
theorem braid_pair {p q : List Λ} {x y : Λ} {t : Fin n → Λ} {i : Fin (n - 1)}
    (ht : List.ofFn t = p ++ [y, x] ++ q) (hi : i.1 = p.length) (over : Bool) :
    braid t [(i, over), (i, over)] = [(p, cross y x over, q), (p, cross x y over, q)] := by
  obtain ⟨i, hi'⟩ := i
  change i = p.length at hi
  obtain ⟨h1, h2⟩ := List.append_inj ((ofFn_eq t ⟨i, hi'⟩).symm.trans ht) (by simp; omega)
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp; omega)
  obtain ⟨h5, h6⟩ : t ⟨i, by omega⟩ = y ∧ t ⟨i + 1, by omega⟩ = x := by simpa using h4
  simp [braid, take_adjSwap t ⟨i, hi'⟩ le_rfl, drop_adjSwap t ⟨i, hi'⟩ le_rfl, adjSwap_left,
    adjSwap_right, h2, h3, h5, h6]

/-- Example.  **Crossings may be changed** in the equivalence for `k = 1`. -/
theorem pEquivalent_cross {p q : List Λ} {x y : Λ} {A B : List (Layer Λ PEmpty.{1})}
    (hA : IsPath τ PEmpty.elim PEmpty.elim [] A (p ++ [x, y] ++ q))
    (hB : IsPath τ PEmpty.elim PEmpty.elim (p ++ [y, x] ++ q) B [])
    (h : ∀ over, IsPath τ PEmpty.elim PEmpty.elim [] (A ++ [(p, cross x y over, q)] ++ B) []) :
    PEquivalent 1 ⟨_, h true⟩ ⟨_, h false⟩ := by
  obtain ⟨n, t, ht⟩ : ∃ (n : ℕ) (t : Fin n → Λ), List.ofFn t = p ++ [y, x] ++ q :=
    ⟨_, _, List.ofFn_get _⟩
  have hn : n = p.length + (q.length + 1 + 1) := by simpa using congrArg List.length ht
  let i : Fin (n - 1) := ⟨p.length, by omega⟩
  have hb := braid_pair ht (i := i) rfl false
  have hA' : IsPath τ PEmpty.elim PEmpty.elim [] (A ++ [(p, cross x y true, q)]) (List.ofFn t) :=
    (isPath_append τ _ _).2 ⟨_, hA, rfl, ht.symm⟩
  have hE : IsPath τ PEmpty.elim PEmpty.elim []
      (A ++ [(p, cross x y true, q)] ++ braid t [(i, false), (i, false)] ++ B) [] := by
    refine (isPath_append τ _ _).2 ⟨_, (isPath_append τ _ _).2 ⟨_, hA', ?_⟩, hB⟩
    rw [hb, ht]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨_, h true⟩, ⟨_, hE⟩, n, t, [(i, false), (i, false)], _, B, .refl _, .symm _ _ (.rel _ _
    (.inl ⟨A, (p, cross x y false, q) :: B, _, _, p, q, .inr (.inr (.inr (.inr (.inr (.inl
      ⟨x, y, true, rfl, rfl⟩))))), ?_, by simp⟩)), ?_, hA', rfl, rfl⟩
  · simp [hb, Layer.whisker]
  · have := inv_mem (PureBraidGroup.σ_sq_mem (n := n) i)
    rwa [pow_two, mul_inv_rev] at this

/-! ### Linking numbers -/

section Linking

variable {G : Type*} [AddCommGroup G] {c : Piece Λ PEmpty.{1} → G}
  (h₁ : ∀ x over, c (cross x x over) = 0)
  (h₂ : ∀ x y over, c (cross x y over) + c (cross y x (!over)) = 0)
  (h₃ : ∀ x y over, c (cross (τ x) y (!over)) = c (cross y x over))
  (h₄ : ∀ x, c (cap x) = 0 ∧ c (cup x) = 0)
include h₁ h₂ h₃ h₄

/-- Commutators of pure braids do not link their strands. -/
theorem total_braid_eq_zero {t : Fin n → Λ} {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries 1) :
    total c (braid t w) = 0 := by
  have key : ∀ {w w' : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
        BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n →
          total c (braid t w) = total c (braid t w') := fun h hw =>
    total_eq_of_isIsotopic c h₁ h₂ (fun z x over => h₃ x z over) h₄
      (isIsotopic_of_regularIsotopic (regularIsotopic_of_mk_eq h (isPath_braid_of_pure τ t hw)
        (isPath_braid_of_pure τ t (h ▸ hw))))
  have hex : ∀ b : BraidGroup n, ∃ w, BraidGroup.mk n (FreeGroup.mk w) = b := fun b => by
    obtain ⟨⟨w⟩, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨w, rfl⟩
  choose W hW using hex
  let f : PureBraidGroup n →* Multiplicative G :=
    .mk' (fun b => .ofAdd (total c (braid t (W b)))) fun a b => congrArg Multiplicative.ofAdd <| by
      rw [key (w' := W a ++ W b) (by simp [mk_append, hW]) (by simp [hW, mul_mem]),
        braid_append_of_pure t (by simp [hW]), total_append, add_comm]
      rfl
  have hf : (PureBraidGroup n).lowerCentralSeries 1 ≤ f.ker.map (PureBraidGroup n).subtype :=
    Subgroup.commutator_le.2 fun a ha b hb =>
      ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹, by simp [MonoidHom.mem_ker], rfl⟩
  obtain ⟨b, hb, h⟩ := hf hw
  exact (key ((hW _).trans h).symm (h ▸ b.2)).trans (congrArg Multiplicative.toAdd hb)

/-- Property.  **`P'_2`-equivalent diagrams have equal linking numbers.**  They are sums over the
crossings, as in `IsotopySanity.linking`, in which each crossing counts `c`. -/
theorem sum_eq_of_pEquivalent (h : PEquivalent 2 D D') :
    (D.1.map fun l => c l.2.1).sum = (D'.1.map fun l => c l.2.1).sum := by
  obtain ⟨E, E', n, t, w, A, B, hE, hE', hw, -, h, h'⟩ := h
  have h₃' := fun z x over => h₃ x z over
  change total c D.1 = total c D'.1
  rw [total_eq_of_isIsotopic c h₁ h₂ h₃' h₄ hE, total_eq_of_isIsotopic c h₁ h₂ h₃' h₄ hE', h, h']
  simp [total_append, total_braid_eq_zero h₁ h₂ h₃ h₄ hw]

end Linking

/-- Two rings side by side, of different colours, and between the cups and the caps a braid. -/
def rings (S : List (Layer (Bool × Bool) PEmpty.{1})) : List (Layer (Bool × Bool) PEmpty.{1}) :=
  [([], cup red, []), ([red], cup blue, [Prod.map id not red])] ++ S ++
    [([red], cap (Prod.map id not blue), [Prod.map id not red]),
      ([], cap (Prod.map id not red), [])]

/-- Example and non-example.  The Hopf link and two separate rings of different colours are
equivalent for `k = 1` and not for `k = 2`: the full twist is no commutator. -/
theorem pEquivalent_hopf :
    ∃ (h : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim [] (rings []) [])
      (h' : IsPath (Prod.map id not) PEmpty.elim PEmpty.elim [] (rings
        [([], cross red blue true, [Prod.map id not blue, Prod.map id not red]),
          ([], cross blue red true, [Prod.map id not blue, Prod.map id not red])]) []),
      PEquivalent 1 ⟨_, h⟩ ⟨_, h'⟩ ∧ ¬ PEquivalent 2 ⟨_, h⟩ ⟨_, h'⟩ := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, fun h => ?_⟩
  · exact ⟨_, _, 4, ![red, blue, Prod.map id not blue, Prod.map id not red],
      [(0, true), (0, true)], [([], cup red, []), ([red], cup blue, [Prod.map id not red])],
      [([red], cap (Prod.map id not blue), [Prod.map id not red]),
        ([], cap (Prod.map id not red), [])], .refl _, .refl _,
      PureBraidGroup.σ_sq_mem (n := 4) 0, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact absurd (sum_eq_of_pEquivalent (c := fun g => match g with
      | .inr (.inr (.inr (x, y, over))) =>
        if x.1 = y.1 then 0 else (if over then 1 else -1) * (if x.2 = y.2 then 1 else -1 : ℤ)
      | _ => 0) (by decide) (by decide) (by decide) (fun _ => ⟨rfl, rfl⟩) h) (by decide)

end Stanford

end Published2.LayeredTangle.BraidSanity
