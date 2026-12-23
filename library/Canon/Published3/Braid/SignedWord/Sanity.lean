/-
Tests of the positive and the negative braid word with given letters.
-/
import Canon.Braid.Perm
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.SortBraid
import Canon.Published3.Braid.HalfTwistWord
import Canon.Published3.Braid.SignedWord
import Canon.Published3.Braid.WordComplement

/-!
# Positive and negative braid words, tested

The braids that the two words represent, their exponent sums and their permutations. A reduced
expression of a permutation goes to the positive braid of the permutation. The positive words are
the words without inverse letters. That of the half twist is one; the word `σ₁ σ₁⁻¹` is none,
although it stands for the trivial braid.
-/

namespace Published3.SignedWordSanity

open _root_.Braid

variable {n : ℕ}

/-- The positive word represents the product of the generators, in the order of the letters. -/
theorem mk_positiveBraidWord (w : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (positiveBraidWord w)) = (w.map BraidGroup.σ).prod :=
  mk_map_true_eq_prod w

/-- The negative word represents the product of the inverses of the generators, in the order of the
letters. -/
theorem mk_negativeBraidWord (w : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (negativeBraidWord w)) =
      (w.map fun i => (BraidGroup.σ i)⁻¹).prod := by
  rw [BraidGroup.mk_eq_lift, FreeGroup.lift_mk, negativeBraidWord, List.map_map]
  rfl

/-- The braid of the positive word is the image of the element of the positive braid monoid that
the letters represent; it is a positive braid. -/
theorem mk_positiveBraidWord_eq_toBraidGroup (w : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (positiveBraidWord w)) =
      PositiveBraidMonoid.toBraidGroup n (PositiveBraidMonoid.mk n (FreeMonoid.ofList w)) := by
  rw [PositiveBraidMonoid.toBraidGroup_mk, mk_positiveBraidWord, BraidGroup.mk_eq_lift]
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-- The braid of the negative word is inverse to that of the positive word with the letters in the
opposite order. -/
theorem mk_negativeBraidWord_reverse (w : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (negativeBraidWord w.reverse)) =
      (BraidGroup.mk n (FreeGroup.mk (positiveBraidWord w)))⁻¹ := by
  rw [mk_negativeBraidWord, mk_positiveBraidWord, List.prod_inv_reverse, List.map_reverse,
    List.map_map]
  rfl

/-- The positive word of a reduced expression represents the positive braid of the permutation. -/
theorem mk_positiveBraidWord_of_isReduced {m : ℕ} {w : List (Fin m)}
    (hw : Garside.Perm.IsReduced w) :
    BraidGroup.mk (m + 1) (FreeGroup.mk (positiveBraidWord (n := m + 1) w)) =
      Hecke.positivePermBraid (Garside.Perm.wordPerm w) :=
  (mk_positiveBraidWord (n := m + 1) w).trans
    (Garside.Perm.permBraid_wordPerm (braidRel_σ m) hw).symm

/-- The exponent sum of the positive word is its number of letters. -/
theorem exponentSum_positiveBraidWord (w : List (Fin (n - 1))) :
    Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (positiveBraidWord w)))) = w.length := by
  rw [mk_positiveBraidWord, toAdd_exponentSum_prod_map_σ]

/-- The exponent sum of the negative word is minus its number of letters. -/
theorem exponentSum_negativeBraidWord (w : List (Fin (n - 1))) :
    Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (negativeBraidWord w)))) = -w.length := by
  have h := mk_negativeBraidWord_reverse w.reverse
  rw [List.reverse_reverse] at h
  rw [h, BraidGroup.toAdd_exponentSum_inv, exponentSum_positiveBraidWord, List.length_reverse]

/-- The two words have the same permutation. -/
theorem toPerm_positiveBraidWord (w : List (Fin (n - 1))) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (positiveBraidWord w))) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (negativeBraidWord w))) := by
  rw [mk_positiveBraidWord, mk_negativeBraidWord]
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h : BraidGroup.toPerm n (BraidGroup.σ i) = BraidGroup.adjSwap n i :=
      BraidGroup.lift_σ _ _ _ i
    simp [ih, h, BraidGroup.adjSwap]

/-- The negative word of a word that is not empty represents no positive braid. -/
theorem mk_negativeBraidWord_notMem (w : List (Fin (n - 1))) (hw : w ≠ []) :
    BraidGroup.mk n (FreeGroup.mk (negativeBraidWord w)) ∉ positiveSubmonoid n := fun h => by
  have h1 := toAdd_exponentSum_nonneg h
  rw [exponentSum_negativeBraidWord] at h1
  exact hw (List.length_eq_zero_iff.1 (by omega))

/-- The positive words are the words in which no inverse of a generator occurs. -/
theorem exists_positiveBraidWord_eq_iff (w : Published3.Braid.Word n) :
    (∃ l, positiveBraidWord l = w) ↔ ∀ i, (i, false) ∉ w := by
  constructor
  · rintro ⟨l, rfl⟩ i h
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h
    exact Bool.noConfusion (congrArg Prod.snd hj)
  · intro h
    refine ⟨w.map Prod.fst, ?_⟩
    refine (List.map_map.trans (List.map_congr_left fun x hx => ?_)).trans (List.map_id w)
    obtain ⟨i, b⟩ := x
    cases b with
    | false => exact absurd hx (h i)
    | true => rfl

/-- The word `σ₁ σ₁⁻¹` is not a positive word, but it stands for the same braid as the empty word,
which is one. -/
theorem not_exists_positiveBraidWord_eq :
    (¬ ∃ l, positiveBraidWord l = ([(0, true), (0, false)] : Published3.Braid.Word 2)) ∧
      BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, false)]) =
        BraidGroup.mk 2 (FreeGroup.mk (positiveBraidWord [])) := by
  refine ⟨fun h => (exists_positiveBraidWord_eq_iff _).1 h 0 (by simp), congrArg _ ?_⟩
  exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := (0 : Fin 1)) (b := true))

/-- The standard word of the half twist is positive. -/
theorem exists_positiveBraidWord_eq_halfTwistWord (n : ℕ) :
    ∃ l, positiveBraidWord l = halfTwistWord n := by
  refine (exists_positiveBraidWord_eq_iff _).2 fun i h => ?_
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hk
  exact Bool.noConfusion (congrArg Prod.snd hj)

/-- In Dehornoy's word reversing a positive word, seen as a word with signs, is the same word. -/
theorem positiveBraidWord_eq_signed (l : List (Fin (n - 1))) :
    positiveBraidWord l = WordComplement.signed (FreeMonoid.ofList l) :=
  rfl

/-- The letters keep their order: the positive and the negative lift of the word `0 1` on three
strands. -/
theorem three_words :
    positiveBraidWord (n := 3) [0, 1] = [(0, true), (1, true)] ∧
      negativeBraidWord (n := 3) [0, 1] = [(0, false), (1, false)] :=
  ⟨rfl, rfl⟩

end Published3.SignedWordSanity
