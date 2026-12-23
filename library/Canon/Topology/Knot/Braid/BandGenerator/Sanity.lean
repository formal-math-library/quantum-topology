import Canon.Topology.Knot.Braid.BandGenerator
import Canon.Lemmas.BraidGroup.BandGenerator

namespace BraidGroup

variable {n : ℕ}

/-! ### Band generators -/

/-- When `t = s + 1` the conjugating product is empty: the band generator of the adjacent
letter `(i + 1, i)` is the Artin generator `σ_i`. -/
theorem bandGenerator_adjacentLetter_eq_sigma (i : Fin (n - 1)) :
    bandGenerator (adjacentLetter i) = sigma i :=
  bandGenerator_adjacentLetter i

/-- The one band generator of `B_3` that is not an Artin generator: the letter `(2, 0)` (the
source's `a_31`) gives `σ_1 σ_0 σ_1⁻¹` (the source's `σ_2 σ_1 σ_2⁻¹`). -/
theorem bandGenerator_two_zero :
    bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) =
      sigma 1 * sigma 0 * (sigma 1)⁻¹ := by
  simp [bandGenerator, sigmaOfNat]

/-- The longest band generator of `B_4`: the letter `(3, 0)` (the source's `a_41`) gives
`σ_2 σ_1 σ_0 σ_1⁻¹ σ_2⁻¹`, the conjugating product being `σ_2 σ_1`, in decreasing order. -/
theorem bandGenerator_three_zero :
    bandGenerator (⟨((3 : Fin 4), 0), by decide⟩ : BandLetter 4) =
      sigma 2 * sigma 1 * sigma 0 * (sigma 1)⁻¹ * (sigma 2)⁻¹ := by
  simp [bandGenerator, sigmaOfNat, List.range_succ, mul_assoc]

/-- The image of the band generator `a_ts` in the symmetric group is the transposition of `t`
and `s`. -/
theorem toPerm_bandGenerator_eq_swap (a : BandLetter n) :
    toPerm n (bandGenerator a) = Equiv.swap a.1.1 a.1.2 :=
  toPerm_bandGenerator a

/-- The band generators of the braid group of the Coxeter matrix of type `A` and those of the
braid group of Artin's presentation correspond under the isomorphism of the two groups. -/
theorem artinEquiv_bandGenerator_eq_band (a : BandLetter n) :
    artinEquiv n (bandGenerator a) = Braid.band a.1.1 a.1.2 :=
  artinEquiv_bandGenerator a

/-- The band generators of two pairs of strands that are disjoint and do not interlace
commute. -/
theorem bandGenerator_commute_of_pos (a b : BandLetter n)
    (h : 0 < ((a.1.1.val : ℤ) - b.1.1.val) * ((a.1.1.val : ℤ) - b.1.2.val) *
      ((a.1.2.val : ℤ) - b.1.1.val) * ((a.1.2.val : ℤ) - b.1.2.val)) :
    bandGenerator a * bandGenerator b = bandGenerator b * bandGenerator a :=
  (bandGenerator_commute a b h).eq

/-- The triangle relations: `a_ts a_sr = a_tr a_ts = a_sr a_tr` for `r < s < t`. -/
theorem bandGenerator_triangle {t s r : Fin n} (hts : s < t) (hsr : r < s) :
    bandGenerator ⟨(t, s), hts⟩ * bandGenerator ⟨(s, r), hsr⟩ =
        bandGenerator ⟨(t, r), hsr.trans hts⟩ * bandGenerator ⟨(t, s), hts⟩ ∧
      bandGenerator ⟨(t, r), hsr.trans hts⟩ * bandGenerator ⟨(t, s), hts⟩ =
        bandGenerator ⟨(s, r), hsr⟩ * bandGenerator ⟨(t, r), hsr.trans hts⟩ :=
  ⟨bandGenerator_mul_bandGenerator hts hsr, bandGenerator_mul_bandGenerator' hts hsr⟩

/-- Distinct pairs of strands have distinct band generators, and no band generator is
trivial. -/
theorem bandGenerator_injective_and_ne_one :
    Function.Injective (bandGenerator (n := n)) ∧ ∀ a : BandLetter n, bandGenerator a ≠ 1 :=
  ⟨bandGenerator_injective, bandGenerator_ne_one⟩

/-- The band generators generate the braid group. -/
theorem closure_range_bandGenerator_eq_top :
    Subgroup.closure (Set.range (bandGenerator (n := n))) = ⊤ :=
  closure_range_bandGenerator n

/-- The two exchanged strands pass on one side of the strands between them: in `B_3` the band
generator `a_31 = σ_2 σ_1 σ_2⁻¹` is not the conjugate `σ_2⁻¹ σ_1 σ_2` by the inverse product,
in which they pass on the other side. -/
theorem bandGenerator_two_zero_ne_back :
    bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) ≠
      (sigma 1)⁻¹ * sigma 0 * sigma 1 := by
  rw [bandGenerator_two_zero]
  intro h
  have h' := congrArg threeCycleHom h
  simp only [map_mul, map_inv, threeCycleHom_sigma_zero, threeCycleHom_sigma_one] at h'
  revert h'
  decide

/-- The band generator `a_31` of `B_3` is not an Artin generator: its permutation exchanges the
outer strands. -/
theorem bandGenerator_two_zero_notMem_range_sigma :
    bandGenerator (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) ∉ Set.range (sigma (n := 3)) := by
  rintro ⟨i, h⟩
  have hp := congrArg (toPerm 3) h
  rw [toPerm_bandGenerator, SigmaWord.toPerm_sigma] at hp
  revert hp
  fin_cases i <;> decide

/-- The braid `σ_0 σ_1` of `B_3` is not a band generator: its permutation is even, while that
of a band generator is a transposition. -/
theorem sigma_zero_mul_sigma_one_notMem_range_bandGenerator :
    sigma 0 * sigma 1 ∉ Set.range (bandGenerator (n := 3)) := by
  rintro ⟨a, h⟩
  have hp := congrArg (fun b => Equiv.Perm.sign (toPerm 3 b)) h
  simp only [toPerm_bandGenerator, map_mul, SigmaWord.toPerm_sigma] at hp
  rw [Equiv.Perm.sign_swap (ne_of_gt a.2), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)] at hp
  revert hp
  decide

/-- The square of the band generator `a_ts` is the pure braid generator of the strands `t` and
`s`, the conjugate of `σ_s²` by the same descending product. -/
theorem bandGenerator_sq_eq_pureGenerator (t : Fin n) (s : Fin t) :
    bandGenerator ⟨(t, ⟨s.val, s.isLt.trans t.isLt⟩), Fin.mk_lt_mk.2 s.isLt⟩ ^ 2 =
      pureGenerator t s := by
  simp [bandGenerator, pureGenerator, conj_pow]

/-! ### Adjacent letters -/

/-- The adjacent letter of index `i` is the pair `(i + 1, i)`. -/
theorem adjacentLetter_val (i : Fin (n - 1)) :
    ((adjacentLetter i).1.1 : ℕ) = i + 1 ∧ ((adjacentLetter i).1.2 : ℕ) = i :=
  ⟨rfl, rfl⟩

/-- The adjacent letters are exactly the band letters `(t, s)` with `t = s + 1`. -/
theorem mem_range_adjacentLetter_iff (a : BandLetter n) :
    a ∈ Set.range (adjacentLetter (n := n)) ↔ a.1.1.val = a.1.2.val + 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro h
    have h1 := a.1.1.isLt
    exact ⟨⟨a.1.2.val, by omega⟩, Subtype.ext (Prod.ext (Fin.ext h.symm) (Fin.ext rfl))⟩

/-- Distinct indices give distinct adjacent letters. -/
theorem adjacentLetter_injective : Function.Injective (adjacentLetter (n := n)) := by
  intro i j h
  have h2 := congrArg (fun a : BandLetter n => a.1.2.val) h
  exact Fin.ext h2

/-- The letter `(2, 0)` of `B_3` is not adjacent. -/
theorem two_zero_notMem_range_adjacentLetter :
    (⟨((2 : Fin 3), 0), by decide⟩ : BandLetter 3) ∉ Set.range (adjacentLetter (n := 3)) := by
  rw [mem_range_adjacentLetter_iff]
  decide

/-! ### The dual Garside element -/

/-- The element `δ` is the product `σ_{n-2} ⋯ σ_1 σ_0` of all Artin generators in decreasing
order. -/
theorem dualGarside_eq_prod_reverse_sigma (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map sigma).prod :=
  dualGarside_eq_prod_sigma n

/-- For `n = 4` the element `δ` is the product `a_43 a_32 a_21` of three band generators,
that is `σ_3 σ_2 σ_1` (here numbered from `0`). -/
theorem dualGarside_four :
    dualGarside 4 = bandGenerator ⟨((3 : Fin 4), 2), by decide⟩ *
        bandGenerator ⟨((2 : Fin 4), 1), by decide⟩ * bandGenerator ⟨((1 : Fin 4), 0), by decide⟩ ∧
      dualGarside 4 = sigma 2 * sigma 1 * sigma 0 := by
  constructor
  · simp [dualGarside, List.finRange_succ, mul_assoc]
    rfl
  · rw [dualGarside_eq_prod_sigma]
    simp [List.finRange_succ, mul_assoc]

/-- For `n = 2` the element `δ` is the generator `σ_0`, and for `n = 3` it is `σ_1 σ_0`. -/
theorem dualGarside_two_three :
    dualGarside 2 = sigma 0 ∧ dualGarside 3 = sigma 1 * sigma 0 := by
  constructor
  · rw [dualGarside_eq_prod_sigma]
    simp [List.finRange_succ]
  · rw [dualGarside_eq_prod_sigma]
    simp [List.finRange_succ]

/-- Below the source's range `n ≥ 2` the product is empty: `δ = 1` in `B_0` and `B_1`. -/
theorem dualGarside_zero_one : dualGarside 0 = 1 ∧ dualGarside 1 = 1 :=
  ⟨rfl, rfl⟩

/-- The two elements `δ` of the library correspond under the isomorphism of the two braid
groups. -/
theorem artinEquiv_dualGarside_eq (n : ℕ) :
    artinEquiv n (dualGarside n) = Braid.dualGarside n :=
  artinEquiv_dualGarside n

/-- Conjugation by `δ` lowers the index of an Artin generator: `δ σ_{i+1} = σ_i δ`. -/
theorem dualGarside_mul_sigma_succ {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    dualGarside n * sigma j = sigma i * dualGarside n :=
  dualGarside_mul_sigma h

/-- The permutation of `δ` is an `n`-cycle: it sends the point `0` to the last point and lowers
every other point by one. -/
theorem toPerm_dualGarside_apply (x : Fin n) :
    (toPerm n (dualGarside n) x).val = if x.val = 0 then n - 1 else x.val - 1 := by
  split_ifs with h
  · have hx : x = ⟨0, by have := x.isLt; omega⟩ := Fin.ext h
    rw [hx, toPerm_dualGarside_apply_zero]
  · rw [toPerm_dualGarside_apply_pos x (by omega)]

/-- The `n`-th power of `δ` is central in the braid group on `n` strands. -/
theorem dualGarside_pow_card_mem_center (n : ℕ) :
    dualGarside n ^ n ∈ Subgroup.center (BraidGroup n) :=
  dualGarside_pow_mem_center n

/-- The order of the factors matters: in `B_3` the element `δ = σ_1 σ_0` is not the ascending
product `σ_0 σ_1`. -/
theorem dualGarside_three_ne_ascending : dualGarside 3 ≠ sigma 0 * sigma 1 := by
  intro h
  have hp := congrArg (fun b => (toPerm 3 b 0).val) h
  simp only [toPerm_dualGarside_apply, map_mul, SigmaWord.toPerm_sigma] at hp
  revert hp
  decide

/-- Every braid is a power of `δ` times a product of band generators, and every band generator
is a left divisor of `δ` among such products. -/
theorem dualGarside_garside_property :
    (∀ W : BraidGroup n, ∃ p : ℤ, ∃ Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))),
      W = dualGarside n ^ p * Q) ∧
    ∀ a : BandLetter n, ∃ Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))),
      bandGenerator a * Q = dualGarside n :=
  ⟨exists_dualGarside_zpow_mul_mem_closure, exists_bandGenerator_mul_eq_dualGarside⟩

/-! ### Positive words and their braids -/

/-- The word `a_{n,n-1} ⋯ a_21` of `δ`: it is a positive word with `n - 1` letters, and its
braid is `δ`. -/
theorem isPositiveBandWord_dualGarside_word (n : ℕ) :
    IsPositiveBandWord ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)) ∧
      ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)).length = n - 1 ∧
      ofBandWord n ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)) =
        dualGarside n := by
  refine ⟨?_, by simp, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · simp [ofBandWord, dualGarside, Function.comp_def]

/-- The one-letter word `a_21⁻¹` of `B_2` is not positive. -/
theorem not_isPositiveBandWord_inv :
    ¬ IsPositiveBandWord [((⟨((1 : Fin 2), 0), by decide⟩ : BandLetter 2), false)] := by
  intro h
  exact absurd (h _ (List.mem_singleton_self _)) (by decide)

/-- The empty word is positive, and a concatenation is positive exactly when both words
are. -/
theorem isPositiveBandWord_nil_append (u v : List (BandLetter n × Bool)) :
    IsPositiveBandWord ([] : List (BandLetter n × Bool)) ∧
      (IsPositiveBandWord (u ++ v) ↔ IsPositiveBandWord u ∧ IsPositiveBandWord v) := by
  refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_⟩
  simp only [IsPositiveBandWord, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    exacts [h1 x hx, h2 x hx]

/-- A word is positive exactly when it is a word in the band letters alone, each taken with
exponent `+1`. -/
theorem isPositiveBandWord_iff_exists_map (w : List (BandLetter n × Bool)) :
    IsPositiveBandWord w ↔ ∃ u : List (BandLetter n), w = u.map fun a => (a, true) := by
  constructor
  · intro h
    refine ⟨w.map Prod.fst, ?_⟩
    rw [List.map_map]
    symm
    conv_rhs => rw [← List.map_id w]
    apply List.map_congr_left
    intro x hx
    exact Prod.ext rfl (h x hx).symm
  · rintro ⟨u, rfl⟩ x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rfl

/-- Positivity belongs to the word and not to its braid: the word `a a⁻¹` is not positive,
yet it represents the trivial braid, as the empty word does. -/
theorem not_isPositiveBandWord_mul_inv (a : BandLetter n) :
    ¬ IsPositiveBandWord [(a, true), (a, false)] ∧ ofBandWord n [(a, true), (a, false)] = 1 := by
  constructor
  · intro h
    exact absurd (h (a, false) (by simp)) Bool.false_ne_true
  · simp [ofBandWord]

/-- The braid of a word is multiplicative in the word, is `1` on the empty word, and reads a
letter `(a, true)` as the band generator of `a` and `(a, false)` as its inverse. -/
theorem ofBandWord_append_nil_singleton (u v : List (BandLetter n × Bool)) (a : BandLetter n) :
    ofBandWord n (u ++ v) = ofBandWord n u * ofBandWord n v ∧ ofBandWord n [] = 1 ∧
      ofBandWord n [(a, true)] = bandGenerator a ∧
      ofBandWord n [(a, false)] = (bandGenerator a)⁻¹ := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [ofBandWord]
  · simp [ofBandWord]
  · simp [ofBandWord]

/-- The braids of the positive words are exactly the products of band generators. -/
theorem exists_isPositiveBandWord_iff_mem_closure (β : BraidGroup n) :
    (∃ w : List (BandLetter n × Bool), IsPositiveBandWord w ∧ ofBandWord n w = β) ↔
      β ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply list_prod_mem
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [if_pos (hw y hy)]
    exact Submonoid.subset_closure ⟨y.1, rfl⟩
  · intro h
    induction h using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨[(a, true)], fun x hx => by rw [List.mem_singleton.1 hx], by simp [ofBandWord]⟩
    | one => exact ⟨[], fun x hx => absurd hx List.not_mem_nil, rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨u, hu, rfl⟩ := ihx
      obtain ⟨v, hv, rfl⟩ := ihy
      exact ⟨u ++ v, ((isPositiveBandWord_nil_append u v).2).2 ⟨hu, hv⟩, by simp [ofBandWord]⟩

/-! ### The set of positive words -/

/-- The two readings of a positive word agree: a word is written with the band letters alone,
each with exponent `+1`, exactly when no inverse letter occurs in it. -/
theorem mem_positiveBandWords_iff (w : List (BandLetter n × Bool)) :
    w ∈ positiveBandWords n ↔ IsPositiveBandWord w := by
  rw [isPositiveBandWord_iff_exists_map]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

/-- The word `a_{n,n-1} ⋯ a_21` of `δ` is a positive word; it has `n - 1` letters and its braid
is `δ`. -/
theorem dualGarside_word_mem_positiveBandWords (n : ℕ) :
    ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)) ∈ positiveBandWords n ∧
      ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)).length = n - 1 ∧
      ofBandWord n ((List.finRange (n - 1)).map fun i => (adjacentLetter i.rev, true)) =
        dualGarside n :=
  ⟨(mem_positiveBandWords_iff _).2 (isPositiveBandWord_dualGarside_word n).1,
    (isPositiveBandWord_dualGarside_word n).2⟩

/-- The one-letter word `a_21⁻¹` of `B_2` is not a positive word. -/
theorem inv_word_notMem_positiveBandWords :
    [((⟨((1 : Fin 2), 0), by decide⟩ : BandLetter 2), false)] ∉ positiveBandWords 2 :=
  fun h => not_isPositiveBandWord_inv ((mem_positiveBandWords_iff _).1 h)

/-- The empty word is positive, and a concatenation is a positive word exactly when both of its
parts are. -/
theorem nil_mem_positiveBandWords_and_append (u v : List (BandLetter n × Bool)) :
    [] ∈ positiveBandWords n ∧
      (u ++ v ∈ positiveBandWords n ↔ u ∈ positiveBandWords n ∧ v ∈ positiveBandWords n) := by
  simp only [mem_positiveBandWords_iff]
  exact isPositiveBandWord_nil_append u v

/-- The word `a a⁻¹` is not a positive word, although it represents the same braid as the
empty word, which is one. -/
theorem mul_inv_word_notMem_positiveBandWords (a : BandLetter n) :
    [(a, true), (a, false)] ∉ positiveBandWords n ∧
      ofBandWord n [(a, true), (a, false)] = ofBandWord n [] :=
  ⟨fun h => (not_isPositiveBandWord_mul_inv a).1 ((mem_positiveBandWords_iff _).1 h),
    (not_isPositiveBandWord_mul_inv a).2⟩

/-- The braids of the positive words are exactly the products of band generators. -/
theorem image_ofBandWord_positiveBandWords :
    ofBandWord n '' positiveBandWords n =
      (Submonoid.closure (Set.range (bandGenerator (n := n))) : Set (BraidGroup n)) := by
  ext β
  rw [SetLike.mem_coe, ← exists_isPositiveBandWord_iff_mem_closure]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (mem_positiveBandWords_iff w).1 hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (mem_positiveBandWords_iff w).2 hw, rfl⟩

end BraidGroup
