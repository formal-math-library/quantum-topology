import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Topology.Knot.BraidExponent
import Canon.Topology.Knot.Braid.Word

/-!
# Tests for words in the braid generators and the shortest word problem

* `ofWord`: values on short words, concatenation, surjectivity, the braid relation read on
  words, and the link with the braid of a word in Artin's presentation, `Braid.BraidGroup.mk`.
* The exponent sum of a word depends only on its class, which bounds the length of every word
  of the class from below.
* `IsShortestWord`: the empty word, positive words and `σ₂σ₁σ₂` for `σ₁σ₂σ₁` are answers; a
  word with a cancelling pair, or a word of another class, is not; answers exist, are no longer
  than the input, have one length, depend only on the class of the input, and are the shortest
  words of Artin's presentation.
-/

namespace BraidGroup.WordTests

variable {n : ℕ}

/-- The signed count of the letters of a word: `+1` for `σ_i`, `-1` for `σ_i⁻¹`. -/
def signedLength (w : List (Fin (n - 1) × Bool)) : ℤ :=
  (w.map fun a => if a.2 then (1 : ℤ) else -1).sum

/-- The empty word represents the identity braid. -/
theorem ofWord_nil (n : ℕ) : ofWord n [] = 1 := rfl

/-- The one-letter word `σ_i` represents the generator `σ_i`. -/
theorem ofWord_pos (i : Fin (n - 1)) : ofWord n [(i, true)] = sigma i := by
  simp [ofWord]

/-- The one-letter word `σ_i⁻¹` represents the inverse of the generator `σ_i`. -/
theorem ofWord_neg (i : Fin (n - 1)) : ofWord n [(i, false)] = (sigma i)⁻¹ := by
  simp [ofWord]

/-- Concatenation of words is multiplication of braids. -/
theorem ofWord_append (u v : List (Fin (n - 1) × Bool)) :
    ofWord n (u ++ v) = ofWord n u * ofWord n v := by
  simp [ofWord]

/-- Every braid is represented by a word. -/
theorem ofWord_surjective (n : ℕ) : Function.Surjective (ofWord n) := by
  intro b
  induction b using PresentedGroup.induction_on with
  | _ z =>
    induction z using FreeGroup.induction_on with
    | C1 => exact ⟨[], rfl⟩
    | of i => exact ⟨[(i, true)], ofWord_pos i⟩
    | inv_of i _ => exact ⟨[(i, false)], by rw [map_inv]; exact ofWord_neg i⟩
    | mul x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u ++ v, by rw [ofWord_append, hu, hv]; exact (map_mul _ x y).symm⟩

/-- The exponent sum of the braid of a word is the signed count of its letters. -/
theorem exponentHom_ofWord (w : List (Fin (n - 1) × Bool)) :
    exponentHom n (ofWord n w) = Multiplicative.ofAdd (signedLength w) := by
  induction w with
  | nil => simp [ofWord, signedLength]
  | cons a w ih =>
    have h : ofWord n (a :: w) = ofWord n [a] * ofWord n w := ofWord_append [a] w
    have ha : exponentHom n (ofWord n [a]) = Multiplicative.ofAdd (if a.2 then (1 : ℤ) else -1) := by
      obtain ⟨i, b⟩ := a
      cases b
      · rw [ofWord_neg, map_inv, exponentHom_sigma]
        rfl
      · rw [ofWord_pos, exponentHom_sigma]
        rfl
    rw [h, map_mul, ih, ha, ← ofAdd_add]
    simp [signedLength]

/-- Words of the same class have the same signed count of letters. -/
theorem signedLength_eq_of_ofWord_eq {u v : List (Fin (n - 1) × Bool)}
    (h : ofWord n u = ofWord n v) : signedLength u = signedLength v := by
  have h1 := congrArg (exponentHom n) h
  rw [exponentHom_ofWord, exponentHom_ofWord] at h1
  exact Multiplicative.ofAdd.injective h1

/-- The signed count of letters is at most the length. -/
theorem signedLength_le_length (w : List (Fin (n - 1) × Bool)) : signedLength w ≤ w.length := by
  induction w with
  | nil => simp [signedLength]
  | cons a w ih =>
    have h : signedLength (a :: w) = (if a.2 then (1 : ℤ) else -1) + signedLength w := by
      simp [signedLength]
    rw [h, List.length_cons]
    push_cast
    split_ifs <;> omega

/-- A positive word has signed count equal to its length. -/
theorem signedLength_of_positive {w : List (Fin (n - 1) × Bool)} (hw : ∀ a ∈ w, a.2 = true) :
    signedLength w = w.length := by
  induction w with
  | nil => simp [signedLength]
  | cons a w ih =>
    have h : signedLength (a :: w) = (if a.2 then (1 : ℤ) else -1) + signedLength w := by
      simp [signedLength]
    rw [h, ih fun b hb => hw b (List.mem_cons_of_mem a hb), if_pos (hw a List.mem_cons_self),
      List.length_cons]
    push_cast
    ring

/-- The generator `σ_i` is not the identity braid. -/
theorem sigma_ne_one (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h1 := congrArg (exponentHom n) h
  rw [exponentHom_sigma, (exponentHom n).map_one, ofAdd_eq_one] at h1
  exact one_ne_zero h1

/-- Artin's braid relation, read on words: `σ₁σ₂σ₁` and `σ₂σ₁σ₂` lie in the same class of `B₃`. -/
theorem ofWord_braid_relation :
    ofWord 3 [(0, true), (1, true), (0, true)] = ofWord 3 [(1, true), (0, true), (1, true)] := by
  have h : (CoxeterMatrix.braidRelation (CoxeterMatrix.A (3 - 1)) 0 1 : FreeGroup (Fin (3 - 1))) ∈
      (CoxeterMatrix.A (3 - 1)).braidRelationsSet := ⟨(0, 1), rfl⟩
  have h1 : (PresentedGroup.mk _ (CoxeterMatrix.braidRelation (CoxeterMatrix.A (3 - 1)) 0 1) :
      BraidGroup 3) = 1 := (PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure h))
  have h3 : (CoxeterMatrix.A (3 - 1)) 0 1 = 3 := by decide
  have h4 : (CoxeterMatrix.A (3 - 1)) 1 0 = 3 := by decide
  simp only [CoxeterMatrix.braidRelation, CoxeterSystem.braidWord, h3, h4,
    CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv] at h1
  rw [mul_inv_eq_one] at h1
  have h2 : ∀ i : Fin (3 - 1), sigma (n := 3) i =
      PresentedGroup.mk (CoxeterMatrix.A (3 - 1)).braidRelationsSet (FreeGroup.of i) := fun _ => rfl
  simp only [ofWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h2]
  rw [← mul_assoc, ← mul_assoc]
  exact h1.symm

/-- The empty word is a shortest word of its class. -/
theorem isShortestWord_nil (n : ℕ) : IsShortestWord n [] [] :=
  ⟨rfl, fun _ _ => Nat.zero_le _⟩

/-- A positive word (no inverse letters) is a shortest word of its class: every word of the class
has the same signed count of letters, which is the length of the positive word. -/
theorem isShortestWord_of_positive {w : List (Fin (n - 1) × Bool)} (hw : ∀ a ∈ w, a.2 = true) :
    IsShortestWord n w w := by
  refine ⟨rfl, fun v hv => ?_⟩
  have h1 := signedLength_eq_of_ofWord_eq hv
  rw [signedLength_of_positive hw] at h1
  have h2 := signedLength_le_length v
  omega

/-- On input `σ₁σ₂σ₁` the word `σ₂σ₁σ₂` is a correct output: it lies in the same class and no
word of the class is shorter. -/
theorem isShortestWord_braid_relation :
    IsShortestWord 3 [(0, true), (1, true), (0, true)] [(1, true), (0, true), (1, true)] := by
  refine ⟨ofWord_braid_relation.symm, fun v hv => ?_⟩
  have h1 := signedLength_eq_of_ofWord_eq hv
  have h3 : signedLength (n := 3) [(0, true), (1, true), (0, true)] = 3 := by
    simp [signedLength]
  rw [h3] at h1
  have h2 := signedLength_le_length v
  simp only [List.length_cons, List.length_nil]
  omega

/-- On input `σ_i σ_i⁻¹` the empty word is a correct output. -/
theorem isShortestWord_cancel (i : Fin (n - 1)) : IsShortestWord n [(i, true), (i, false)] [] := by
  refine ⟨?_, fun _ _ => Nat.zero_le _⟩
  simp [ofWord]

/-- The word `σ_i σ_i⁻¹` is not a correct output on itself: the empty word is shorter. -/
theorem not_isShortestWord_cancel (i : Fin (n - 1)) :
    ¬ IsShortestWord n [(i, true), (i, false)] [(i, true), (i, false)] := by
  intro h
  have h1 := h.2 [] (isShortestWord_cancel i).1
  simp at h1

/-- A word of another class is not a correct output: `σ_i` is not an answer on the empty word. -/
theorem not_isShortestWord_other_class (i : Fin (n - 1)) : ¬ IsShortestWord n [] [(i, true)] := by
  intro h
  have h1 := h.1
  rw [ofWord_pos, ofWord_nil] at h1
  exact sigma_ne_one i h1

/-- The problem has an answer on every input. -/
theorem exists_isShortestWord (w : List (Fin (n - 1) × Bool)) : ∃ w', IsShortestWord n w w' := by
  classical
  have hne : ∃ k, ∃ v : List (Fin (n - 1) × Bool), ofWord n v = ofWord n w ∧ v.length = k :=
    ⟨w.length, w, rfl, rfl⟩
  obtain ⟨v, hv, hlen⟩ := Nat.find_spec hne
  refine ⟨v, hv, fun u hu => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨u, hu, rfl⟩

/-- An answer is never longer than the input. -/
theorem IsShortestWord.length_le {w w' : List (Fin (n - 1) × Bool)} (h : IsShortestWord n w w') :
    w'.length ≤ w.length :=
  h.2 w rfl

/-- Two answers on the same input have the same length. -/
theorem IsShortestWord.length_eq {w w₁ w₂ : List (Fin (n - 1) × Bool)}
    (h₁ : IsShortestWord n w w₁) (h₂ : IsShortestWord n w w₂) : w₁.length = w₂.length :=
  le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1)

/-- Being an answer depends only on the class of the input. -/
theorem isShortestWord_congr {w v w' : List (Fin (n - 1) × Bool)} (h : ofWord n w = ofWord n v) :
    IsShortestWord n w w' ↔ IsShortestWord n v w' := by
  unfold IsShortestWord
  rw [h]

/-- The word `σ₁σ₁⁻¹` of `B₂` represents the identity braid. -/
theorem ofWord_cancel_two : ofWord 2 [(0, true), (0, false)] = 1 := by
  simp [ofWord]

/-- The letters of a word are multiplied from left to right: in `B₃` the word `σ₁σ₂` represents
`σ₁ * σ₂`. -/
theorem ofWord_two_letters : ofWord 3 [(0, true), (1, true)] = sigma 0 * sigma 1 := by
  simp [ofWord]

/-- On input `σ₁σ₁⁻¹` in `B₂` the empty word is a correct output. -/
theorem isShortestWord_cancel_two : IsShortestWord 2 [(0, true), (0, false)] [] :=
  isShortestWord_cancel 0

/-- In `B₂` the word `σ₁σ₁⁻¹` is not a correct output on itself, although it is no longer than
the input. -/
theorem not_isShortestWord_cancel_two :
    ¬ IsShortestWord 2 [(0, true), (0, false)] [(0, true), (0, false)] :=
  not_isShortestWord_cancel 0

/-- In `B₂` the word `σ₁⁻¹` is not a correct output on input `σ₁`, although no word of the class
of `σ₁` is shorter: it lies in another class. -/
theorem not_isShortestWord_inv_two : ¬ IsShortestWord 2 [(0, true)] [(0, false)] := by
  intro h
  have h1 := signedLength_eq_of_ofWord_eq h.1
  simp [signedLength] at h1

/-- Link with Artin's presentation: the isomorphism `BraidGroup.artinEquiv` onto the braid group
of Artin's presentation sends the braid of a word to the braid that the same word represents
there. -/
theorem artinEquiv_ofWord_eq_mk (w : List (Fin (n - 1) × Bool)) :
    artinEquiv n (ofWord n w) = Braid.BraidGroup.mk n (FreeGroup.mk w) := by
  rw [artinEquiv_ofWord]
  induction w with
  | nil => exact (map_one _).symm
  | cons a w ih =>
    have h : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := rfl
    rw [h, map_mul, List.map_cons, List.prod_cons, ih]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · exact (map_inv (Braid.BraidGroup.mk n) (FreeGroup.of i)).symm
    · rfl

/-- Two words represent the same braid exactly when they do so in Artin's presentation. -/
theorem ofWord_eq_iff_mk_eq (u v : List (Fin (n - 1) × Bool)) :
    ofWord n u = ofWord n v ↔
      Braid.BraidGroup.mk n (FreeGroup.mk u) = Braid.BraidGroup.mk n (FreeGroup.mk v) := by
  rw [← artinEquiv_ofWord_eq_mk, ← artinEquiv_ofWord_eq_mk, (artinEquiv n).injective.eq_iff]

/-- The answers of the shortest word problem are the shortest words of Artin's presentation:
`w'` is an answer on input `w` exactly when it represents the same braid of
`Braid.BraidGroup n` as `w` and no word representing that braid is shorter. -/
theorem isShortestWord_iff_artin (w w' : List (Fin (n - 1) × Bool)) :
    IsShortestWord n w w' ↔
      Braid.BraidGroup.mk n (FreeGroup.mk w') = Braid.BraidGroup.mk n (FreeGroup.mk w) ∧
        ∀ v : List (Fin (n - 1) × Bool),
          Braid.BraidGroup.mk n (FreeGroup.mk v) = Braid.BraidGroup.mk n (FreeGroup.mk w) →
            w'.length ≤ v.length := by
  unfold IsShortestWord
  simp only [ofWord_eq_iff_mk_eq]

end BraidGroup.WordTests
