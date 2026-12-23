/-
Tests for the linking matrix of a sliced link diagram.
-/
import Canon.FoamCategories.Kirby.Framing
import Canon.Lemmas.ReshetikhinTuraev.ClosureDiagramLinking
import Canon.Published3.Tangle.BraidClosure
import Canon.Published3.Tangle.LinkingMatrix
import Canon.Published3.Tangle.StandardDiagrams
import Canon.Published3.Tangle.Writhe.Sanity
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# Tests for the linking matrix

* The matrix is symmetric, although only the crossings at which one component passes over the other
  are counted.
* The diagonal entries are the self-writhes.
* Circles have framing `0`, circles with a curl `1` or `-1`, and the two components of the Hopf link
  have linking number `1` or `-1`, depending on the crossings and on the directions.
* For the closure of a braid word this is the linking matrix of the library, which is also that of
  the planar diagram of the closure.
* The entries are the linking numbers of `FoamCat.FramedTangle`.
-/

namespace Published3.SlicedLinkingMatrixSanity

open Diagram.Layered SlicedTangle

universe u v

variable {I : Type u} {K : Type v} [DecidableEq I] {bot top : K → List (TangleEnd I)}

/-- The diagonal entries are the self-writhes of the components. -/
theorem linkingMatrix_self (T : SlicedTangle bot top [] []) (i : I) :
    T.linkingMatrix i i = T.selfWrithe i := by
  unfold linkingMatrix selfWrithe
  simp only [Matrix.of_apply]
  congr 2
  funext ⟨p, g, q⟩
  rcases g with c | a | a | ⟨a, b, _ | _⟩
  · rfl
  · rfl
  · rfl
  · exact if_congr and_comm rfl rfl
  · rfl

/-! ### Symmetry -/

section Symmetry

/-- The direction of an end as a sign. -/
def direction (e : TangleEnd I) : ℤ := if e.2 then 1 else -1

/-- The number of the ends of a row with the colour `i`, counted with their directions. -/
def count (i : I) (s : List (TangleEnd I)) : ℤ :=
  (s.map fun e => if e.1 = i then direction e else 0).sum

/-- The number of the pairs of an end with the colour `i` and an end with the colour `j` on its
right, counted with their directions. -/
def pairs (i j : I) : List (TangleEnd I) → ℤ
  | [] => 0
  | e :: s => (if e.1 = i then direction e else 0) * count j s + pairs i j s

theorem count_append (i : I) (s t : List (TangleEnd I)) :
    count i (s ++ t) = count i s + count i t := by
  simp [count]

theorem pairs_append (i j : I) (s t : List (TangleEnd I)) :
    pairs i j (s ++ t) = pairs i j s + count i s * count j t + pairs i j t := by
  induction s with
  | nil => simp [pairs, count]
  | cons e s ih =>
    simp only [List.cons_append, pairs, ih, count_append]
    simp only [count, List.map_cons, List.sum_cons]
    ring

/-- A simple tangle changes the number of pairs by the difference of the two signed numbers of
crossings. -/
theorem linkingSign_sub [IsEmpty K] {i j : I} (h : i ≠ j) (l : SimpleTangle I K) :
    ElementaryTangle.linkingSign i j l.2.1 - ElementaryTangle.linkingSign j i l.2.1 =
      pairs i j (l.dom TangleEnd.flip bot) - pairs i j (l.cod TangleEnd.flip top) := by
  obtain ⟨p, g, q⟩ := l
  have hc : ∀ k, count k (g.dom TangleEnd.flip bot) = count k (g.cod TangleEnd.flip top) := by
    intro k
    rcases g with c | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | ⟨a, b, over⟩
    · exact isEmptyElim c
    all_goals simp [Piece.dom, Piece.cod, count, TangleEnd.flip, direction, add_comm]
    all_goals split_ifs <;> rfl
  have hp : ElementaryTangle.linkingSign i j g - ElementaryTangle.linkingSign j i g =
      pairs i j (g.dom TangleEnd.flip bot) - pairs i j (g.cod TangleEnd.flip top) := by
    rcases g with c | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | ⟨⟨a, _ | _⟩, ⟨b, _ | _⟩, _ | _⟩
    · exact isEmptyElim c
    all_goals
      simp only [Piece.dom, Piece.cod, pairs, count, TangleEnd.flip, direction,
        ElementaryTangle.linkingSign, ElementaryTangle.sign]
    all_goals by_cases h1 : a = i <;> by_cases h2 : a = j <;> simp_all <;> split_ifs <;> simp_all
  simp only [Layer.dom, Layer.cod, pairs_append, count_append, hc, hp]
  ring

/-- **The linking matrix is symmetric**: the crossings at which `i` passes over `j` and those at
which `j` passes over `i` give the same number. -/
theorem linkingMatrix_comm [IsEmpty K] (T : SlicedTangle bot top [] []) (i j : I) :
    T.linkingMatrix i j = T.linkingMatrix j i := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  have key : ∀ (w : List (SimpleTangle I K)) {s t : List (TangleEnd I)},
      IsPath TangleEnd.flip bot top s w t →
      (w.map fun l => ElementaryTangle.linkingSign i j l.2.1).sum -
        (w.map fun l => ElementaryTangle.linkingSign j i l.2.1).sum =
          pairs i j s - pairs i j t := by
    intro w
    induction w with
    | nil => rintro s _ rfl; simp
    | cons l w ih =>
      rintro s t ⟨rfl, hw⟩
      have h1 := linkingSign_sub (bot := bot) (top := top) h l
      have h2 := ih hw
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact sub_eq_zero.1 ((key T.1 T.2).trans (sub_self _))

end Symmetry

/-! ### Examples -/

/-- A circle has framing `0`. -/
theorem linkingMatrix_circle (a : TangleEnd I) :
    (circle a : SlicedTangle bot top [] []).linkingMatrix = 0 :=
  rfl

/-- A circle with a positive or a negative curl has framing `1` or `-1`, whichever way it runs. -/
theorem linkingMatrix_curledCircle (upward : Bool) :
    (curledCircle ((), upward) true : SlicedTangle (K := Empty) Empty.elim Empty.elim [] []
        ).linkingMatrix = 1 ∧
      (curledCircle ((), upward) false : SlicedTangle (K := Empty) Empty.elim Empty.elim [] []
        ).linkingMatrix = -1 := by
  cases upward <;> decide

/-- The components of the Hopf link have framing `0` and linking number `1` if both strands run
upwards and the strand from the lower left is over; otherwise the linking number is `-1`. -/
theorem linkingMatrix_hopfLink :
    (hopfLink (0, true) (1, true) true : SlicedTangle (I := Fin 2) (K := Empty) Empty.elim
        Empty.elim [] []).linkingMatrix = !![0, 1; 1, 0] ∧
      (hopfLink (0, true) (1, true) false : SlicedTangle (I := Fin 2) (K := Empty) Empty.elim
        Empty.elim [] []).linkingMatrix = !![0, -1; -1, 0] ∧
      (hopfLink (0, true) (1, false) true : SlicedTangle (I := Fin 2) (K := Empty) Empty.elim
        Empty.elim [] []).linkingMatrix = !![0, -1; -1, 0] := by
  decide

/-! ### Comparison -/

/-- The entries are the linking numbers of the closed components of a framed tangle. -/
theorem linkingMatrix_eq_linkingNumber {r : ℕ} (T : FoamCat.FramedTangle r [] []) (i j : Fin r) :
    SlicedTangle.linkingMatrix (K := PEmpty.{1}) (bot := PEmpty.elim) (top := PEmpty.elim)
      ⟨T.layers, T.isPath⟩ (some i) (some j) = T.linkingNumber i j := by
  let T' : SlicedTangle (I := Option (Fin r)) (K := PEmpty.{1}) PEmpty.elim PEmpty.elim [] [] :=
    ⟨T.layers, T.isPath⟩
  change T'.linkingMatrix (some i) (some j) = _
  unfold FoamCat.FramedTangle.linkingNumber
  split_ifs with h
  · subst h
    exact (linkingMatrix_self T' (some i)).trans (WritheSanity.selfWrithe_eq_framing T i)
  have h2 : FoamCat.crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i)
      T.layers = T'.linkingMatrix (some i) (some j) + T'.linkingMatrix (some j) (some i) := by
    unfold FoamCat.crossingSum linkingMatrix
    simp only [Matrix.of_apply]
    rw [← List.sum_map_add]
    congr 2
    funext ⟨p, g, q⟩
    have hij : ∀ a : Option (Fin r), ¬ (a = some i ∧ a = some j) := fun a h' =>
      h (Option.some_injective _ (h'.1.symm.trans h'.2))
    rcases g with c | a | a | ⟨⟨a, x⟩, ⟨b, y⟩, _ | _⟩
    · rfl
    · rfl
    · rfl
    all_goals
      simp only [ElementaryTangle.linkingSign, ElementaryTangle.sign, FoamCat.crossingSign]
      by_cases h1 : a = some i <;> by_cases h2 : a = some j <;> simp_all
  rw [h2, ← linkingMatrix_comm T' (some i) (some j)]
  omega

section Braid

open ReshetikhinTuraev

variable {n : ℕ}

/-- The signed number of the crossings of two families of strands of a braid word. -/
theorem sum_crossingAux {J : Type*} [DecidableEq J] (m : Fin n → J) (c d : J)
    (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) :
    ∑ a, ∑ b, (if m a = c ∧ m b = d then crossingAux w p a b else 0) =
      ((braidTangles w fun x => (m (p x), true) : List (SimpleTangle J Empty)).map fun l =>
        ElementaryTangle.linkingSign c d l.2.1 + ElementaryTangle.linkingSign d c l.2.1).sum := by
  induction w generalizing p with
  | nil => simp [crossingAux, braidTangles]
  | cons l w ih =>
    obtain ⟨k, e⟩ := l
    have hk : p ⟨k.val, by omega⟩ ≠ p ⟨k.val + 1, by omega⟩ := by simp
    have h1 : ∀ a b : Fin n, (if m a = c ∧ m b = d then crossingAux ((k, e) :: w) p a b else 0) =
        (if a = p ⟨k.val, by omega⟩ then if b = p ⟨k.val + 1, by omega⟩ then
          if m a = c ∧ m b = d then (if e then 1 else -1) else 0 else 0 else 0) +
        (if a = p ⟨k.val + 1, by omega⟩ then if b = p ⟨k.val, by omega⟩ then
          if m a = c ∧ m b = d then (if e then 1 else -1) else 0 else 0 else 0) +
        if m a = c ∧ m b = d then crossingAux w (p * Braid.BraidGroup.adjSwap n k) a b else 0 := by
      intro a b
      rw [crossingAux]
      generalize p ⟨k.val, _⟩ = u at hk
      generalize p ⟨k.val + 1, _⟩ = v at hk
      generalize crossingAux w (p * Braid.BraidGroup.adjSwap n k) a b = x
      by_cases h : m a = c ∧ m b = d
      · simp only [if_pos h]
        by_cases ha : a = u <;> by_cases hb : b = u <;> by_cases ha' : a = v <;>
          by_cases hb' : b = v <;> simp_all
      · simp only [if_neg h, ite_self, add_zero]
    simp only [h1, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    refine congrArg (· + _) ?_
    change _ = ElementaryTangle.linkingSign c d (.cross _ _ e) +
      ElementaryTangle.linkingSign d c (.cross _ _ e)
    cases e <;> simp [ElementaryTangle.linkingSign, ElementaryTangle.sign, Piece.cross, and_comm,
      add_comm]

/-- The components of the closure of a braid word, as names of the strands, are carried to
themselves. -/
theorem braidEnds_component (w : List (Fin (n - 1) × Bool)) :
    braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w)) (fun a => (Component.mk w a, true)) =
      fun a => (Component.mk w a, true) := by
  funext a
  refine Prod.ext (Quotient.sound (s := Equiv.Perm.SameCycle.setoid (Braid.strandPerm w))
    ⟨1, ?_⟩) rfl
  rw [zpow_one, Braid.strandPerm_eq_toPerm_inv]
  exact Equiv.symm_apply_apply _ a

omit [DecidableEq I] in
/-- The cups and the caps of a closure add nothing to a sum that they do not enter. -/
theorem sum_rightClosure (f : ElementaryTangle I K → ℤ) (hcup : ∀ a, f (.cup a) = 0)
    (hcap : ∀ a, f (.cap a) = 0) {s : List (TangleEnd I)} (T : SlicedTangle bot top s s) :
    ((rightClosure T).1.map fun l => f l.2.1).sum = (T.1.map fun l => f l.2.1).sum := by
  have h1 : ∀ s : List (TangleEnd I), ((cupsWord s).map fun l => f l.2.1).sum = 0 := fun s => by
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [cupsWord, List.map_cons, List.map_map, List.sum_cons]
      exact (congrArg₂ (· + ·) (hcup a) ih).trans (add_zero 0)
  have h2 : ∀ s : List (TangleEnd I), ((capsWord s).map fun l => f l.2.1).sum = 0 := fun s => by
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [capsWord, List.map_cons, List.sum_cons]
      exact (congrArg₂ (· + ·) (hcap a) ih).trans (add_zero 0)
  simp [rightClosure, partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups,
    nestedCaps, Layer.whisker, Function.comp_def, h1, h2]

/-- The permutation of one letter. -/
theorem toPerm_singleton (l : Fin (n - 1) × Bool) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk [l])) =
      Braid.BraidGroup.adjSwap n l.1 := by
  rw [Braid.BraidGroup.toPerm_mk_cons, ← FreeGroup.one_eq_mk, map_one, map_one, mul_one]

/-- The permutation of a reversed word is the inverse permutation. -/
theorem toPerm_reverse (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse)) =
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  induction w with
  | nil => rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, inv_one]
  | cons l w ih =>
    rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, ih, toPerm_singleton,
      Braid.BraidGroup.toPerm_mk_cons, mul_inv_rev]
    exact congrArg (_ * ·) (Equiv.swap_inv _ _).symm

/-- The simple tangles of a word that is made of two parts. -/
theorem braidTangles_append {J : Type*} (u w : List (Fin (n - 1) × Bool))
    (s : Fin n → TangleEnd J) :
    (braidTangles (u ++ w) s : List (SimpleTangle J Empty)) = braidTangles u s ++
      braidTangles w (braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk u)) s) := by
  induction u generalizing s with
  | nil => simp [braidTangles, braidEnds, ← FreeGroup.one_eq_mk]
  | cons l u ih =>
    simp only [List.cons_append, braidTangles, ih]
    rw [braidEnds, braidEnds, Braid.BraidGroup.toPerm_mk_cons]
    rfl

/-- A word and the reversed word have the same crossings, with the two strands exchanged. -/
theorem sum_braidTangles_reverse {J : Type*} (f : ElementaryTangle J Empty → ℤ)
    (hf : ∀ a b o, f (.cross a b o) = f (.cross b a o)) (w : List (Fin (n - 1) × Bool))
    (s : Fin n → TangleEnd J) :
    ((braidTangles w.reverse (braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w)) s)).map
      fun l => f l.2.1).sum = ((braidTangles w s).map fun l => f l.2.1).sum := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih =>
    have h₁ : braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk (l :: w))) s =
        braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w))
          (s ∘ Braid.BraidGroup.adjSwap n l.1) := by
      rw [braidEnds, braidEnds, Braid.BraidGroup.toPerm_mk_cons]
      rfl
    have h₂ : braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))
        (braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w)) (s ∘ Braid.BraidGroup.adjSwap n l.1)) =
          s ∘ Braid.BraidGroup.adjSwap n l.1 := by
      rw [braidEnds, braidEnds, toPerm_reverse]
      funext x
      simp
    rw [List.reverse_cons, braidTangles_append, h₁, h₂]
    simp only [List.map_append, List.sum_append, ih, braidTangles, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [add_comm]
    refine congrArg (· + _) ?_
    refine (hf _ _ _).trans ?_
    simp [Braid.BraidGroup.adjSwap, braidLetterTangle]

/-- For the closure of a braid word whose strands run upwards, with any names of the components, the
entries of the linking matrix are half of the signed numbers of crossings. -/
theorem two_mul_linkingMatrix {J : Type*} [DecidableEq J] (w : List (Fin (n - 1) × Bool))
    (m : Fin n → J) (h : braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w)) (fun a => (m a, true)) =
      fun a => (m a, true)) (c d : J) :
    2 * (closedBraidDiagram (Empty.elim : Empty → _) Empty.elim w (fun a => (m a, true))
      h).linkingMatrix c d = ((braidTangles w fun a => (m a, true) :
        List (SimpleTangle J Empty)).map fun l =>
          ElementaryTangle.linkingSign c d l.2.1 + ElementaryTangle.linkingSign d c l.2.1).sum := by
  have h2 : ∀ c d : J, (closedBraidDiagram (Empty.elim : Empty → _) Empty.elim w
      (fun a => (m a, true)) h).linkingMatrix c d = ((braidTangles w fun a => (m a, true) :
        List (SimpleTangle J Empty)).map fun l => ElementaryTangle.linkingSign c d l.2.1).sum :=
    fun c d => sum_rightClosure (ElementaryTangle.linkingSign c d) (fun _ => rfl) (fun _ => rfl) _
  rw [List.sum_map_add, ← h2, ← h2, linkingMatrix_comm _ d c, two_mul]

/-- **For the closure of a braid word** whose strands run upwards, with the components as colours,
this is the linking matrix of the closed braid. -/
theorem linkingMatrix_closedBraidDiagram (w : List (Fin (n - 1) × Bool)) :
    (closedBraidDiagram (Empty.elim : Empty → _) Empty.elim w (fun a => (Component.mk w a, true))
      (braidEnds_component w)).linkingMatrix = ReshetikhinTuraev.linkingMatrix w := by
  ext c d
  have h1 := (sum_crossingAux (Component.mk w) c d w 1).trans
    (two_mul_linkingMatrix w (Component.mk w) (braidEnds_component w) c d).symm
  simp only [ReshetikhinTuraev.linkingMatrix, ReshetikhinTuraev.crossing, h1]
  omega

/-- The components of the closure of a braid word as names of the strands of the reversed word. -/
theorem braidEnds_component_reverse (w : List (Fin (n - 1) × Bool)) :
    braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse)) (fun a => (Component.mk w a, true)) =
      fun a => (Component.mk w a, true) := by
  have h := braidEnds_component w
  rw [braidEnds] at h ⊢
  rw [toPerm_reverse]
  funext a
  simpa using (congrFun h ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n
    (FreeGroup.mk w)))⁻¹ a)).symm

/-- The closure of the reversed word has the same linking matrix. -/
theorem linkingMatrix_closedBraidDiagram_reverse (w : List (Fin (n - 1) × Bool)) :
    (closedBraidDiagram (Empty.elim : Empty → _) Empty.elim w.reverse
      (fun a => (Component.mk w a, true)) (braidEnds_component_reverse w)).linkingMatrix =
        ReshetikhinTuraev.linkingMatrix w := by
  rw [← linkingMatrix_closedBraidDiagram]
  ext c d
  have h := sum_braidTangles_reverse (fun g : ElementaryTangle (Component w) Empty =>
    ElementaryTangle.linkingSign c d g + ElementaryTangle.linkingSign d c g) (fun a b o => ?_) w
      fun a => (Component.mk w a, true)
  · rw [braidEnds_component] at h
    have h1 := two_mul_linkingMatrix w _ (braidEnds_component w) c d
    have h2 := two_mul_linkingMatrix w.reverse _ (braidEnds_component_reverse w) c d
    omega
  · cases o <;> simp only [ElementaryTangle.linkingSign, ElementaryTangle.sign, Piece.cross,
      and_comm, eq_comm (a := a.2), add_comm, if_true, Bool.false_eq_true, if_false]

/-- For closed braids the matrix is that of the planar diagram of the closure: the entry at the
components through two darts of this diagram is the entry at the components of the strands. -/
theorem linkingMatrix_closureDiagram (w : List (Fin (n - 1) × Bool))
    (d d' : (Braid.closureDiagram w).Dart) :
    (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
        ((Braid.closureDiagram w).componentOf d) ((Braid.closureDiagram w).componentOf d') =
      (closedBraidDiagram (Empty.elim : Empty → _) Empty.elim w
        (fun a => (Component.mk w a, true)) (braidEnds_component w)).linkingMatrix
          (Component.mk w (startOf w (Braid.dartPoint w d).1.val (Braid.dartPoint w d).2))
          (Component.mk w (startOf w (Braid.dartPoint w d').1.val (Braid.dartPoint w d').2)) := by
  rw [linkingMatrix_closedBraidDiagram]
  exact ReshetikhinTuraev.linkingMatrix_closureDiagram w d d'

end Braid

end Published3.SlicedLinkingMatrixSanity
