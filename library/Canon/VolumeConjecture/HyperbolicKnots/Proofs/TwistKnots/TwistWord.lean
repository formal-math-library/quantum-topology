import Canon.Lemmas.Links3.Proofs.Diagram.TwistCodes
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.FullTwist

/-!
# The signed Gauss words of twist knots

The twist knot diagram `J(2, ± 2 m)` has a signed Gauss word in which the two strands pass through
the band of `m` full twists in opposite directions.  One full twist after the other is turned into
a doubled kink, without a change of the coloured Jones polynomials of the code.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.twistWord`: the word of a clasp and `m` full twists, `i` of
  them turned into doubled kinks.

## Main results

* `KashaevVolumeConjecture.TwistKnots.isIso_gauss_twistWord_zero`: the word of the diagram.
* `KashaevVolumeConjecture.TwistKnots.coloredJones_twistWord`: the words have one coloured Jones
  polynomial.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace KashaevVolumeConjecture.TwistKnots

variable (t : Bool) (m : ℕ)

/-- The first pass through the band with `m` full twists, the first `i` of them undone. -/
def front (i : ℕ) : List ℕ := (List.range m).flatMap fun j =>
  if j < i then [entry (2 * j + 1) (!t), entry (2 * m + 3 + 2 * j) (!t),
    entry (2 * m + 3 + 2 * j) t, entry (2 * j) t]
  else [entry (2 * j) t, entry (2 * j + 1) (!t)]

/-- The second pass. -/
def back (i : ℕ) : List ℕ := (List.range m).reverse.flatMap fun j =>
  if j < i then [entry (2 * m + 2 + 2 * j) t, entry (2 * j + 1) t, entry (2 * j) (!t),
    entry (2 * m + 2 + 2 * j) (!t)]
  else [entry (2 * j + 1) t, entry (2 * j) (!t)]

/-- The signed Gauss word of a clasp and `m` full twists, `i` of them turned into doubled kinks. -/
def twistWord (i : ℕ) : SignedWord where
  word := entry (2 * m) true :: (front t m i ++ entry (2 * m) false :: entry (2 * m + 1) true ::
    (back t m i ++ [entry (2 * m + 1) false]))
  signs := List.replicate (2 * m) (!t) ++ [false, false] ++ List.replicate (2 * i) t

variable {t m}

/-- The list of the numbers below `m`, split at `i`. -/
theorem range_eq_append {i : ℕ} (hi : i < m) :
    List.range m = List.range i ++ i :: List.range' (i + 1) (m - i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i + (k + 1) := ⟨m - i - 1, by omega⟩
  rw [List.range_eq_range', ← List.range'_append_1, List.range_eq_range', List.range'_succ]
  simp

/-- Undoing one more full twist. -/
theorem coloredJones_twistWord_succ {i : ℕ} (hi : i < m) (h : (twistWord t m i).Valid) :
    (twistWord t m (i + 1)).Valid ∧ ∀ n : ℤ, (twistWord t m (i + 1)).diagram.coloredJones n =
      (twistWord t m i).diagram.coloredJones n := by
  set f : ℕ → ℕ → List ℕ := fun i j =>
    if j < i then [entry (2 * j + 1) (!t), entry (2 * m + 3 + 2 * j) (!t),
      entry (2 * m + 3 + 2 * j) t, entry (2 * j) t]
    else [entry (2 * j) t, entry (2 * j + 1) (!t)] with hf
  set g : ℕ → ℕ → List ℕ := fun i j =>
    if j < i then [entry (2 * m + 2 + 2 * j) t, entry (2 * j + 1) t, entry (2 * j) (!t),
      entry (2 * m + 2 + 2 * j) (!t)]
    else [entry (2 * j + 1) t, entry (2 * j) (!t)] with hg
  set rest := List.range' (i + 1) (m - i - 1)
  have hlow : ∀ (F : ℕ → ℕ → List ℕ), (∀ j, j ≠ i → F (i + 1) j = F i j) →
      (List.range i).flatMap (F (i + 1)) = (List.range i).flatMap (F i) ∧
      rest.flatMap (F (i + 1)) = rest.flatMap (F i) ∧
      (List.range i).reverse.flatMap (F (i + 1)) = (List.range i).reverse.flatMap (F i) ∧
      rest.reverse.flatMap (F (i + 1)) = rest.reverse.flatMap (F i) := fun F hF => by
    have h1 : ∀ j ∈ List.range i, F (i + 1) j = F i j := fun j hj =>
      hF j (List.mem_range.1 hj).ne
    have h2 : ∀ j ∈ rest, F (i + 1) j = F i j := fun j hj =>
      hF j (by have := (List.mem_range'_1.1 hj).1; omega)
    refine ⟨List.flatMap_congr h1, List.flatMap_congr h2,
      List.flatMap_congr fun j hj => h1 j (List.mem_reverse.1 hj),
      List.flatMap_congr fun j hj => h2 j (List.mem_reverse.1 hj)⟩
  have hf' : ∀ j, j ≠ i → f (i + 1) j = f i j := fun j hj => by
    simp only [hf, show j < i + 1 ↔ j < i by omega]
  have hg' : ∀ j, j ≠ i → g (i + 1) j = g i j := fun j hj => by
    simp only [hg, show j < i + 1 ↔ j < i by omega]
  have hfront : ∀ k, front t m k = (List.range i).flatMap (f k) ++ (f k i ++ rest.flatMap (f k)) :=
    fun k => by rw [front, range_eq_append hi]; simp [hf, rest]
  have hback : ∀ k, back t m k = rest.reverse.flatMap (g k) ++
      (g k i ++ (List.range i).reverse.flatMap (g k)) := fun k => by
    rw [back, range_eq_append hi]; simp [hg, rest]
  obtain ⟨f1, f2, -, -⟩ := hlow f hf'
  obtain ⟨-, -, g1, g2⟩ := hlow g hg'
  set s := (twistWord t m i).signs with hs
  have hlen : s.length = 2 * m + 2 + 2 * i := by simp [hs, twistWord]; ring
  have hsign : ∀ e < 2 * m, s.getD e false = !t := fun e he => by
    simp [hs, twistWord, List.getElem?_append_left, he]
  have hW : twistWord t m i = ⟨(entry (2 * m) true :: (List.range i).flatMap (f i)) ++
      entry (2 * i) t :: entry (2 * i + 1) (!t) ::
        ((rest.flatMap (f i) ++ entry (2 * m) false :: entry (2 * m + 1) true ::
          rest.reverse.flatMap (g i)) ++ entry (2 * i + 1) t :: entry (2 * i) (!t) ::
            ((List.range i).reverse.flatMap (g i) ++ [entry (2 * m + 1) false])), s⟩ := by
    rw [hs, twistWord, hfront, hback]
    simp [hf, hg]
  have hV : twistWord t m (i + 1) = ⟨(entry (2 * m) true :: (List.range i).flatMap (f i)) ++
      entry (2 * i + 1) (!t) :: entry (s.length + 1) (!t) :: entry (s.length + 1) t ::
        entry (2 * i) t :: ((rest.flatMap (f i) ++ entry (2 * m) false :: entry (2 * m + 1) true ::
          rest.reverse.flatMap (g i)) ++ entry s.length t :: entry (2 * i + 1) t ::
            entry (2 * i) (!t) :: entry s.length (!t) ::
              ((List.range i).reverse.flatMap (g i) ++ [entry (2 * m + 1) false])),
        s ++ [t, t]⟩ := by
    rw [hlen, hs, twistWord, hfront, hback, f1, f2, g1, g2]
    have e : List.replicate (2 * (i + 1)) t = List.replicate (2 * i) t ++ [t, t] := by
      rw [mul_add, List.replicate_add]
      rfl
    rw [e]
    simp [hf, hg, twistWord, show 2 * m + 2 + 2 * i + 1 = 2 * m + 3 + 2 * i by ring]
  rw [hW] at h ⊢
  rw [hV]
  exact coloredJones_fullTwist h (hsign _ (by omega)) (hsign _ (by omega))

/-- An even number of values in pairs. -/
theorem map_range_two_mul {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.range (2 * m)).map f = (List.range m).flatMap fun j => [f (2 * j), f (2 * j + 1)] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ]
    simp [ih]

/-- An even number of values in pairs, backwards. -/
theorem map_range_two_mul_reverse {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.range (2 * m)).map (fun i => f (2 * m - 1 - i)) =
      (List.range m).reverse.flatMap fun j => [f (2 * j + 1), f (2 * j)] := by
  have h : (List.range (2 * m)).map (fun i => 2 * m - 1 - i) = (List.range (2 * m)).reverse := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [show (fun i => f (2 * m - 1 - i)) = f ∘ fun i => 2 * m - 1 - i from rfl, ← List.map_map, h,
    List.map_reverse, map_range_two_mul, List.reverse_flatMap]
  simp [Function.comp_def]

open Canon Canon.TwistKnot in
/-- The word of a clasp and `m` full twists is read along the knot `J(2, ± 2 m)`. -/
theorem twistWord_zero_word {l : ℤ} (hl : l.natAbs = 2 * m) (ht : t = !decide (l < 0)) :
    (twistWord t m 0).word =
      (List.range (2 * l.natAbs + 4)).map fun j => entry (visit l j).1 (visit l j).2 := by
  have e : 2 * l.natAbs + 4 = 1 + (2 * m + (2 + (2 * m + 1))) := by omega
  have hodd : ¬Odd (2 * m) := by simp
  have hover : ∀ j, firstPassOver l (2 * j) = t ∧ firstPassOver l (2 * j + 1) = !t := fun j => by
    subst ht
    constructor <;> by_cases h : l < 0 <;> simp [firstPassOver, h]
  have h₀ : (List.range 1).map (fun j => entry (visit l j).1 (visit l j).2) =
      [entry (2 * m) true] := by simp [visit, hl]
  have h₁ : (List.range (2 * m)).map (fun j => entry (visit l (1 + j)).1 (visit l (1 + j)).2) =
      front t m 0 := by
    rw [map_range_two_mul (fun j => entry (visit l (1 + j)).1 (visit l (1 + j)).2), front]
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [visit, visit]
    simp [hl, show 1 + 2 * j ≤ 2 * m by omega, show 1 + (2 * j + 1) ≤ 2 * m by omega, hover]
  have h₂ : (List.range 2).map (fun j => entry (visit l (1 + (2 * m + j))).1
      (visit l (1 + (2 * m + j))).2) = [entry (2 * m) false, entry (2 * m + 1) true] := by
    simp [visit, hl, List.range_succ, if_neg hodd,
      show 1 + 2 * m = 2 * m + 1 by omega, show 1 + (2 * m + 1) = 2 * m + 2 by omega]
  have h₃ : (List.range (2 * m)).map (fun j => entry (visit l (1 + (2 * m + (2 + j)))).1
      (visit l (1 + (2 * m + (2 + j)))).2) = back t m 0 := by
    have : ∀ j ∈ List.range (2 * m), entry (visit l (1 + (2 * m + (2 + j)))).1
        (visit l (1 + (2 * m + (2 + j)))).2 =
        (fun c => entry c (!firstPassOver l c)) (2 * m - 1 - j) := fun j hj => by
      have hj := List.mem_range.1 hj
      have hc : 2 * (2 * m) + 2 - (1 + (2 * m + (2 + j))) = 2 * m - 1 - j := by omega
      rw [visit]
      simp [hl, show ¬1 + (2 * m + (2 + j)) ≤ 2 * m by omega,
        show 1 + (2 * m + (2 + j)) ≠ 2 * m + 1 by omega,
        show 1 + (2 * m + (2 + j)) ≠ 2 * m + 2 by omega,
        show 1 + (2 * m + (2 + j)) ≤ 2 * (2 * m) + 2 by omega, hc]
    rw [List.map_congr_left this, map_range_two_mul_reverse (fun c => entry c (!firstPassOver l c)),
      back]
    exact List.flatMap_congr fun j _ => by simp [hover]
  have h₄ : (List.range 1).map (fun j => entry (visit l (1 + (2 * m + (2 + (2 * m + j))))).1
      (visit l (1 + (2 * m + (2 + (2 * m + j))))).2) = [entry (2 * m + 1) false] := by
    simp [visit, hl, show 1 + (2 * m + (2 + 2 * m)) = 2 * (2 * m) + 3 by omega,
      show ¬2 * (2 * m) + 3 ≤ 2 * m by omega, show 2 * (2 * m) + 2 ≠ 2 * m by omega,
      show 2 * (2 * m) + 1 ≠ 2 * m by omega]
  rw [e, List.range_add, List.range_add, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]
  rw [h₀, h₁, h₂, h₃, h₄]
  simp [twistWord]

section Standard

open Canon Canon.TwistKnot

variable {l : ℤ} (hl : l.natAbs = 2 * m) (ht : t = !decide (l < 0))

include hl ht

/-- The word of a clasp and `m` full twists has both visits of every crossing. -/
theorem valid_twistWord_zero : (twistWord t m 0).Valid := by
  have hs : (twistWord t m 0).size = l.natAbs + 2 := by simp [twistWord, size, hl]
  rw [Valid, twistWord_zero_word hl ht, hs]
  refine (List.Subperm.perm_of_length_le (List.subperm_of_subset List.nodup_range fun x hx => ?_)
    (by simp; omega)).symm
  have hx' := List.mem_range.1 hx
  obtain ⟨j, hj, hv⟩ := exists_visit l (c := x / 2) (by omega) (x % 2 == 1)
  refine List.mem_map.2 ⟨j, List.mem_range.2 hj, ?_⟩
  rw [hv]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [entry, h] <;> omega

/-- The word of a clasp and `m` full twists is the Gauss diagram of `J(2, ± 2 m)`. -/
theorem isIso_gauss_twistWord_zero {D : UnorientedDiagram} (hl0 : l ≠ 0) (hD : HasTwistCode l D)
    (h0 : D.numFreeCircles = 0) :
    (orientedDiagram hl0 hD).gaussDiagram.IsIso (twistWord t m 0).gauss := by
  have hs : (twistWord t m 0).size = l.natAbs + 2 := by simp [twistWord, size, hl]
  have hV := valid_twistWord_zero hl ht
  set W := twistWord t m 0 with hW
  have hn : D.numCrossings = W.size := hD.1.trans hs.symm
  refine ⟨?_, finCongr hn, fun a => ?_, fun x => ?_⟩
  · exact h0.trans (if_neg (by omega)).symm
  · have ha : (a : ℕ) < D.numCrossings := a.isLt
    have ha' : (a : ℕ) < 2 * m + 2 := by rwa [hD.1, hl] at ha
    show W.signs[(a : ℕ)]'(ha.trans_eq hn) = crossingPositive l a
    by_cases h : (a : ℕ) < 2 * m
    · simp [hW, twistWord, crossingPositive, hl, h, ht]
    · have : (a : ℕ) = 2 * m ∨ (a : ℕ) = 2 * m + 1 := by omega
      rcases this with h | h <;> simp [hW, twistWord, crossingPositive, hl, h]
  · obtain ⟨j, hj, hv⟩ := exists_visit l (c := x.1) (x.1.isLt.trans_eq hD.1) x.2
    have hx : traversal hl0 hD j = x :=
      Prod.ext (Fin.ext (congrArg Prod.fst hv :)) (congrArg Prod.snd hv :)
    have hnext : (orientedDiagram hl0 hD).gaussDiagram.next x = traversal hl0 hD (j + 1) := by
      rw [← hx]
      show (orientedDiagram hl0 hD).visitOfSlot _ = _
      rw [edge_traversal hl0 hD hj, LinkDiagram.visitOfSlot_inSlot]
    have hcode : ∀ i, visitCode (Prod.map (finCongr hn) id (traversal hl0 hD i)) =
        entry (visit l i).1 (visit l i).2 := fun i => by
      simp only [visitCode, entry, traversal, crossing, Prod.map, finCongr_apply, Fin.val_cast, id]
      cases (visit l i).2 <;> rfl
    have hword : W.word = _ := twistWord_zero_word hl ht
    have hlen : W.word.length = 2 * l.natAbs + 4 := by simp [hword]
    have hget : ∀ i (hi : i < W.word.length), W.word[i] = entry (visit l i).1 (visit l i).2 :=
      fun i hi => by simp [hword]
    have key : W.word.formPerm (entry (visit l j).1 (visit l j).2) =
        entry (visit l (j + 1)).1 (visit l (j + 1)).2 := by
      rw [← hget j (by omega), List.formPerm_apply_getElem _ hV.nodup, hget]
      rcases Nat.lt_or_ge (j + 1) (2 * l.natAbs + 4) with h | h
      · rw [Nat.mod_eq_of_lt (by omega)]
      · obtain rfl : j = 2 * l.natAbs + 3 := by omega
        rw [show 2 * l.natAbs + 3 + 1 = 2 * l.natAbs + 4 by rfl, hlen, Nat.mod_self, ← hcode,
          ← hcode, (traversal_period hl0 hD).1]
    exact visitCode_injective ((hV.visitCode_next _).trans ((congrArg W.word.formPerm
      ((congrArg (fun y => visitCode (Prod.map (finCongr hn) id y)) hx.symm).trans
        (hcode j))).trans (key.trans ((congrArg (fun y => visitCode (Prod.map (finCongr hn) id y))
          hnext).trans (hcode (j + 1))).symm)))

/-- The words with any number of full twists undone are valid and have the coloured Jones
polynomials of the diagram. -/
theorem coloredJones_twistWord {i : ℕ} (hi : i ≤ m) : (twistWord t m i).Valid ∧
    ∀ n : ℤ, (twistWord t m i).diagram.coloredJones n =
      (twistWord t m 0).diagram.coloredJones n := by
  induction i with
  | zero => exact ⟨valid_twistWord_zero hl ht, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨h, e⟩ := ih (by omega)
    obtain ⟨h', e'⟩ := coloredJones_twistWord_succ (by omega) h
    exact ⟨h', fun n => (e' n).trans (e n)⟩

end Standard

end KashaevVolumeConjecture.TwistKnots
