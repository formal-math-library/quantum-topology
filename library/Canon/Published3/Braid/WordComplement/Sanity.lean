import Canon.Published3.Braid.WordComplement
import Canon.Lemmas.Links3.Braid.WordReversing
import Canon.Lemmas.Braid.ClassicalGarside

/-!
# Tests for complements of letters and word reversing

Two words represent the same element of the monoid that a complement presents exactly when finitely
many replacements lead from one to the other. The complement with `f x y = y` for different letters
presents the free commutative monoid, that of a Coxeter matrix with finite entries its Artin monoid.
The complement of the Coxeter matrix of type `A` is computed; it presents the positive braid monoid,
completes two generators to their least common right multiple there, and is coherent. The words
found by reversing are unique and complete the given words to a common right multiple. A complement
on three letters that is not coherent is given as well.
-/

namespace Published3.WordComplement.Sanity

open Braid

variable {α : Type*}

/-! ### The monoid presented by a complement -/

/-- The word of a letter and itself is empty. -/
theorem word_self (f : WordComplement α) (x : α) : (f.word x x).length = 0 := by
  rw [f.word_self]; rfl

/-- In the monoid that a complement presents, two letters with their complements are equal. -/
theorem wordClass_of_mul_word (f : WordComplement α) (x y : α) :
    f.wordClass (FreeMonoid.of x) * f.wordClass (f.word x y) =
      f.wordClass (FreeMonoid.of y) * f.wordClass (f.word y x) := by
  rw [← map_mul, ← map_mul, wordClass_rel]

/-- The universal property: a family of elements of a monoid that satisfies the relations of the
complement extends uniquely to a homomorphism. -/
theorem existsUnique_hom (f : WordComplement α) {M : Type*} [Monoid M] (g : α → M)
    (hg : ∀ x y, g x * FreeMonoid.lift g (f.word x y) = g y * FreeMonoid.lift g (f.word y x)) :
    ∃! φ : f.ComplementedMonoid →* M, ∀ x, φ (f.wordClass (FreeMonoid.of x)) = g x := by
  refine ⟨PresentedMonoid.lift (rels := f.relation) g ?_, fun x => ?_, fun φ hφ => ?_⟩
  · rintro u v ⟨x, y, rfl, rfl⟩
    simpa using hg x y
  · exact PresentedMonoid.lift_of (rels := f.relation) g _
  · exact PresentedMonoid.ext f.relation fun x => (hφ x).trans
      (PresentedMonoid.lift_of (rels := f.relation) g _).symm

/-- One step between positive words: a factor `x (f x y)` is replaced by `y (f y x)`. -/
def Step (f : WordComplement α) (u v : FreeMonoid α) : Prop :=
  ∃ (a b : FreeMonoid α) (x y : α),
    u = a * (FreeMonoid.of x * f.word x y) * b ∧ v = a * (FreeMonoid.of y * f.word y x) * b

/-- Two words represent the same element of the monoid that a complement presents exactly when
finitely many steps, each the replacement of a factor `x (f x y)` by `y (f y x)`, lead from one to
the other. -/
theorem wordClass_eq_iff_reflTransGen_step (f : WordComplement α) (u v : FreeMonoid α) :
    f.wordClass u = f.wordClass v ↔ Relation.ReflTransGen (Step f) u v := by
  have hsymm : Std.Symm (Step f) := ⟨fun u v ⟨a, b, x, y, hu, hv⟩ => ⟨a, b, y, x, hv, hu⟩⟩
  constructor
  · intro h
    have hmul : ∀ {p q : FreeMonoid α} (a b : FreeMonoid α), Relation.ReflTransGen (Step f) p q →
        Relation.ReflTransGen (Step f) (a * p * b) (a * q * b) := by
      intro p q a b hpq
      refine Relation.ReflTransGen.lift (fun w => a * w * b) ?_ _ _ hpq
      rintro _ _ ⟨c, d, x, y, rfl, rfl⟩
      exact ⟨a * c, d * b, x, y, by simp only [mul_assoc], by simp only [mul_assoc]⟩
    let c : Con (FreeMonoid α) :=
      { r := Relation.ReflTransGen (Step f)
        iseqv := ⟨fun _ => .refl, fun h => Relation.ReflTransGen.stdSymm.symm _ _ h,
          fun h k => h.trans k⟩
        mul' := fun {p q r s} hpq hrs => by
          have h1 := hmul 1 r hpq
          have h2 := hmul q 1 hrs
          rw [one_mul, one_mul] at h1
          rw [mul_one, mul_one] at h2
          exact h1.trans h2 }
    have hle : conGen f.relation ≤ c := Con.conGen_le.2 fun p q hpq => by
      obtain ⟨x, y, rfl, rfl⟩ := hpq
      exact .single ⟨1, 1, x, y, by simp, by simp⟩
    exact hle (PresentedMonoid.mk_eq_mk_iff.1 h)
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨a, b, x, y, rfl, rfl⟩ := hstep
      rw [ih, map_mul, map_mul, map_mul _ (a * _), map_mul _ a, wordClass_rel]

/-- The complement with `f x y = y` for different letters `x` and `y`. Its relations say that the
letters commute. -/
def commuting (α : Type*) [DecidableEq α] : WordComplement α where
  word x y := if x = y then 1 else FreeMonoid.of y
  word_self _ := if_pos rfl

/-- The complement with `f x y = y` for different letters presents the free commutative monoid: two
words represent the same element exactly when they are permutations of each other. -/
theorem wordClass_commuting_eq_iff [DecidableEq α] (u v : FreeMonoid α) :
    (commuting α).wordClass u = (commuting α).wordClass v ↔ u.toList.Perm v.toList := by
  have hne {x y : α} (h : x ≠ y) : (commuting α).word x y = FreeMonoid.of y := if_neg h
  constructor
  · rw [wordClass_eq_iff_reflTransGen_step]
    intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨a, b, x, y, rfl, rfl⟩ := h
      refine ih.trans (List.Perm.append_right b.toList (List.Perm.append_left a.toList ?_))
      obtain rfl | h := eq_or_ne x y
      · exact .refl _
      · rw [hne h, hne h.symm]
        exact List.Perm.swap y x []
  · intro h
    have key (l m : List α) (h : l.Perm m) : (commuting α).wordClass (FreeMonoid.ofList l) =
        (commuting α).wordClass (FreeMonoid.ofList m) := by
      induction h with
      | nil => rfl
      | cons x _ ih => rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, map_mul, map_mul, ih]
      | swap x y l =>
        simp only [FreeMonoid.ofList_cons, map_mul, ← mul_assoc]
        obtain rfl | h := eq_or_ne x y
        · rfl
        · have h' := wordClass_of_mul_word (commuting α) y x
          rw [hne h, hne h.symm] at h'
          rw [h']
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact key _ _ h

/-! ### The complement of a Coxeter matrix -/

/-- For an entry `2` the complement is one letter, so that the two generators commute. -/
theorem artinComplement_word_of_two {B : Type*} (M : CoxeterMatrix B) {s t : B} (h : M s t = 2) :
    (artinComplement M).word s t = FreeMonoid.of t := by
  simp only [artinComplement, h]; rfl

/-- For an entry `3` the complement has two letters, so that the two generators satisfy the braid
relation. -/
theorem artinComplement_word_of_three {B : Type*} (M : CoxeterMatrix B) {s t : B}
    (h : M s t = 3) : (artinComplement M).word s t = FreeMonoid.of t * FreeMonoid.of s := by
  simp only [artinComplement, h]; rfl

/-- For an entry `4` the complement has three letters. -/
theorem artinComplement_word_of_four {B : Type*} (M : CoxeterMatrix B) {s t : B} (h : M s t = 4) :
    (artinComplement M).word s t = FreeMonoid.of t * FreeMonoid.of s * FreeMonoid.of t := by
  simp only [artinComplement, h]; rfl

/-- For a Coxeter matrix with finite entries, the letters satisfy the braid relations in the monoid
that its complement presents. -/
theorem braidRelationHolds_artinComplement {B : Type*} (M : CoxeterMatrix B)
    (hM : ∀ s t, M s t ≠ 0) (s t : B) : M.BraidRelationHolds
      (fun i => (artinComplement M).wordClass (FreeMonoid.of i)) s t := by
  have key (s t : B) : ((CoxeterMatrix.alternatingWordFrom s t (M s t)).map
      fun i => (artinComplement M).wordClass (FreeMonoid.of i)).prod =
        (artinComplement M).wordClass (FreeMonoid.of s * (artinComplement M).word s t) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hM s t)
    have hmap (l : List B) : (l.map fun i => (artinComplement M).wordClass (FreeMonoid.of i)).prod =
        (artinComplement M).wordClass (FreeMonoid.ofList l) := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.prod_cons, ih, FreeMonoid.ofList_cons, map_mul]
    have hw : (artinComplement M).word s t =
        FreeMonoid.ofList (CoxeterMatrix.alternatingWordFrom t s k) := by simp [artinComplement, hk]
    rw [hmap, hw, hk]
    rfl
  rw [CoxeterMatrix.BraidRelationHolds, key, M.symmetric s t, key, wordClass_rel]

/-- The complement of a Coxeter matrix with finite entries presents its Artin monoid: elements of a
monoid that satisfy the braid relations are the images of the letters under exactly one
homomorphism. -/
theorem existsUnique_hom_artinComplement {B : Type*} (M : CoxeterMatrix B)
    (hM : ∀ s t, M s t ≠ 0) {N : Type*} [Monoid N] (g : B → N)
    (hg : ∀ s t, M.BraidRelationHolds g s t) :
    ∃! φ : (artinComplement M).ComplementedMonoid →* N,
      ∀ s, φ ((artinComplement M).wordClass (FreeMonoid.of s)) = g s := by
  have key (s t : B) : g s * FreeMonoid.lift g ((artinComplement M).word s t) =
      ((CoxeterMatrix.alternatingWordFrom s t (M s t)).map g).prod := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hM s t)
    rw [artinComplement, FreeMonoid.lift_ofList, hk, CoxeterMatrix.alternatingWordFrom]
    simp
  refine existsUnique_hom _ g fun s t => ?_
  rw [key, key, M.symmetric t s]
  exact hg s t

/-- The complement of the Coxeter matrix of type `A` presents the positive braid monoid. -/
theorem exists_mulEquiv_positiveBraidMonoid (n : ℕ) :
    ∃ e : (artinComplement (CoxeterMatrix.A (n - 1))).ComplementedMonoid ≃* PositiveBraidMonoid n,
      ∀ i, e ((artinComplement (CoxeterMatrix.A (n - 1))).wordClass (FreeMonoid.of i)) =
        PositiveBraidMonoid.σ i := by
  set f := artinComplement (CoxeterMatrix.A (n - 1)) with hf
  have hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      f.word i j = FreeMonoid.of j ∧ f.word j i = FreeMonoid.of i := by
    intro i j h
    have hij : i ≠ j := by rintro rfl; omega
    rw [hf, artinComplement_A_word, artinComplement_A_word, if_neg hij, if_neg hij.symm,
      if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  have hnear : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      f.word i j = FreeMonoid.of j * FreeMonoid.of i ∧
        f.word j i = FreeMonoid.of i * FreeMonoid.of j := by
    intro i j h
    have hij : i ≠ j := by rintro rfl; omega
    rw [hf, artinComplement_A_word, artinComplement_A_word, if_neg hij, if_neg hij.symm,
      if_pos (.inr h), if_pos (.inl h)]
    exact ⟨rfl, rfl⟩
  have hrel : ∀ i j : Fin (n - 1), i.val < j.val →
      PositiveBraidMonoid.σ i * FreeMonoid.lift PositiveBraidMonoid.σ (f.word i j) =
        PositiveBraidMonoid.σ j * FreeMonoid.lift PositiveBraidMonoid.σ (f.word j i) := by
    intro i j h
    rcases Nat.lt_or_ge (i.val + 1) j.val with h' | h'
    · rw [(hfar i j h').1, (hfar i j h').2]
      simpa using PositiveBraidMonoid.σ_comm h'
    · have h'' : i.val + 1 = j.val := by omega
      rw [(hnear i j h'').1, (hnear i j h'').2]
      simpa [mul_assoc] using PositiveBraidMonoid.σ_braid h''
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom f (PositiveBraidMonoid.σ (n := n)) fun i j => by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hrel i j h
    · rw [Fin.ext h]
    · exact (hrel j i h).symm
  let ψ : PositiveBraidMonoid n →* f.ComplementedMonoid :=
    PositiveBraidMonoid.lift (fun i => f.wordClass (FreeMonoid.of i))
      (fun i j h => by
        have := wordClass_of_mul_word f i j
        rwa [(hfar i j h).1, (hfar i j h).2] at this)
      (fun i j h => by
        have := wordClass_of_mul_word f i j
        rwa [(hnear i j h).1, (hnear i j h).2, map_mul, map_mul, ← mul_assoc, ← mul_assoc] at this)
  have hψ : ∀ i, ψ (PositiveBraidMonoid.σ i) = f.wordClass (FreeMonoid.of i) :=
    PositiveBraidMonoid.lift_σ _ _ _
  refine ⟨φ.toMulEquiv ψ ?_ ?_, hφ⟩
  · exact PresentedMonoid.ext f.relation fun i => (congrArg ψ (hφ i)).trans (hψ i)
  · exact PositiveBraidMonoid.hom_ext fun i => (congrArg φ (hψ i)).trans (hφ i)

/-- In the positive braid monoid the complement completes two generators to their least common right
multiple: if `σ i * x = σ j * y`, then `x` and `y` are the elements that the words of the complement
represent, followed by one positive braid. -/
theorem exists_eq_mk_word_mul {n : ℕ} {i j : Fin (n - 1)} {x y : PositiveBraidMonoid n}
    (h : PositiveBraidMonoid.σ i * x = PositiveBraidMonoid.σ j * y) :
    ∃ z, x = PositiveBraidMonoid.mk n ((artinComplement (CoxeterMatrix.A (n - 1))).word i j) * z ∧
      y = PositiveBraidMonoid.mk n ((artinComplement (CoxeterMatrix.A (n - 1))).word j i) * z := by
  have hc : ∀ a b : Fin (n - 1), FreeMonoid.ofList (Garside.artinCompl (n - 1) a b) =
      (artinComplement (CoxeterMatrix.A (n - 1))).word a b := by
    intro a b
    rw [artinComplement_A_word]
    by_cases hab : a = b
    · simp [Garside.artinCompl, Garside.slCompl, hab]
    · by_cases h' : a.val + 1 = b.val ∨ b.val + 1 = a.val
      · rw [if_neg hab, if_pos h'.symm, Garside.artinCompl,
          (Garside.slCompl_near _ (Garside.finAdj_symm _) hab h').1]
        rfl
      · rw [if_neg hab, if_neg (mt Or.symm h'), Garside.artinCompl,
          (Garside.slCompl_far _ (Garside.finAdj_symm _) hab h').1]
        rfl
  simp only [← hc]
  exact Complemented.presented_main (f := Garside.artinCompl (n - 1))
    (rels := artinMonoidRel n) (PositiveBraidMonoid.isArtinRel n).equiv_of_rel
    (fun a b => by
      simpa [FreeMonoid.ofList_cons] using (PositiveBraidMonoid.isArtinRel n).rel_compl a b)
    (Garside.slCompl_self _) (Garside.slCompl_length _ (Garside.finAdj_symm _))
    (Garside.slCompl_cube _ (Garside.finAdj_symm _) (Garside.finAdj_triangle _)) h

/-! ### Reversing -/

/-- In the braid monoid on three strands the word `σ₁⁻¹ σ₂` is reversed to `σ₂ σ₁ (σ₁ σ₂)⁻¹`. -/
theorem reverses_three : (artinComplement (CoxeterMatrix.A 2)).Reverses
    [(0, false), (1, true)] [(1, true), (0, true), (1, false), (0, false)] := by
  have h := reverses_cell (f := artinComplement (CoxeterMatrix.A 2)) 0 1
  rw [artinComplement_A_word, artinComplement_A_word] at h
  exact h

/-- A factor `x⁻¹ x` is cancelled. -/
theorem reverses_cancel (f : WordComplement α) (x : α) :
    f.Reverses [(x, false), (x, true)] [] := by
  have h := reverses_cell (f := f) x x
  rwa [f.word_self] at h

/-- A factor `x x⁻¹` is not touched: this word is reversible only to itself. -/
theorem eq_of_reverses (f : WordComplement α) (x : α) (w : List (α × Bool))
    (h : f.Reverses [(x, true), (x, false)] w) : w = [(x, true), (x, false)] := by
  rcases h.cases_head with h | ⟨d, hd, -⟩
  · exact h.symm
  · exact absurd hd (not_reversingStep_signed (FreeMonoid.of x) (FreeMonoid.of x) d)

/-- The word that completes `u` to a common multiple of `u` and `v` is unique. -/
theorem isCompletion_unique {f : WordComplement α} {u v w w' : FreeMonoid α}
    (h : f.IsCompletion u v w) (h' : f.IsCompletion u v w') : w = w' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact (ha.unique hb).1

/-- For two letters the word found by reversing is the word of the complement. -/
theorem isCompletion_of (f : WordComplement α) (x y : α) :
    f.IsCompletion (FreeMonoid.of x) (FreeMonoid.of y) (f.word x y) :=
  ⟨f.word y x, reverses_cell x y⟩

/-- The word found by reversing completes `u` to a right multiple of `v` in the monoid that the
complement presents. -/
theorem dvd_of_isCompletion {f : WordComplement α} {u v w : FreeMonoid α}
    (h : f.IsCompletion u v w) : f.wordClass v ∣ f.wordClass (u * w) := by
  obtain ⟨w', h⟩ := h
  exact ⟨f.wordClass w', by rw [h.wordClass_mul_eq, map_mul]⟩

/-! ### Coherence -/

/-- The complement of the positive braid monoid is coherent. -/
theorem isCoherent_braid (n : ℕ) :
    (artinComplement (CoxeterMatrix.A (n - 1))).IsCoherent :=
  isCoherent_artinComplement_A (n - 1)

/-- A complement on the letters `0`, `1`, `2` that presents the monoid with the relations
`0 = 1`, `0 = 2` and `1 1 = 2`. -/
def incoherent : WordComplement (Fin 3) where
  word x y := if x = 1 ∧ y = 2 then FreeMonoid.of 1 else 1
  word_self x := by
    rw [if_neg]
    rintro ⟨rfl, h⟩
    exact absurd h (by decide)

/-- Not every complement is coherent: in the monoid of `incoherent` the letter `1` is not trivial,
but it is the last word that the condition compares with the empty word. -/
theorem not_isCoherent_incoherent : ¬ incoherent.IsCoherent := by
  intro h
  obtain ⟨u, v, hu, hv, huv⟩ := h 0 1 2
  have h1 : incoherent.IsCompletion (incoherent.word 0 1) (incoherent.word 0 2) 1 :=
    ⟨1, Relation.ReflTransGen.refl⟩
  have h2 : incoherent.IsCompletion (incoherent.word 1 0) (incoherent.word 1 2)
      (FreeMonoid.of 1) := ⟨1, Relation.ReflTransGen.refl⟩
  rw [isCompletion_unique hu h1, isCompletion_unique hv h2] at huv
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom incoherent (M := ℕ) (fun _ => 0) (by simp)
  have := congrArg φ huv
  rw [map_one, map_one, hφ] at this
  exact one_ne_zero this

end Published3.WordComplement.Sanity
