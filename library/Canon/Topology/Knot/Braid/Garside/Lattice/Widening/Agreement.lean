import Canon.Topology.Knot.Braid.Garside.Lattice

namespace BraidGroup

/-- Helper lemma: there is a homomorphism `B_n → ℤ` (written multiplicatively), the exponent sum,
that sends every band generator to `1`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, unnumbered. -/
theorem exists_hom_bandGenerator_eq_ofAdd_one (n : ℕ) :
    ∃ f : BraidGroup n →* Multiplicative ℤ,
      ∀ a : BandLetter n, f (bandGenerator a) = Multiplicative.ofAdd 1 := by
  have hr : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
      FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, List.map_const',
      List.prod_replicate, CoxeterSystem.length_alternatingWord, (CoxeterMatrix.A _).symmetric i j,
      mul_inv_cancel]
  obtain ⟨f, hs⟩ : ∃ f : BraidGroup n →* Multiplicative ℤ,
      ∀ i, f (sigma i) = Multiplicative.ofAdd 1 :=
    ⟨PresentedGroup.toGroup hr, fun i => PresentedGroup.toGroup.of _⟩
  refine ⟨f, fun a => ?_⟩
  have h1 : a.1.2.val < a.1.1.val := a.2
  have h2 := a.1.1.isLt
  have hk : a.1.2.val < n - 1 := by omega
  simp only [bandGenerator, sigmaOfNat, dif_pos hk]
  rw [map_mul, map_mul, map_inv, hs, mul_comm _ (Multiplicative.ofAdd 1), mul_assoc,
    mul_inv_cancel, mul_one]

/-- Helper lemma: a positive band word has exponent sum its length.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem hom_prod_map_bandGenerator {n : ℕ} (f : BraidGroup n →* Multiplicative ℤ)
    (hf : ∀ a : BandLetter n, f (bandGenerator a) = Multiplicative.ofAdd 1)
    (w : List (BandLetter n)) :
    f (w.map bandGenerator).prod = Multiplicative.ofAdd (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, hf, List.length_cons, Nat.cast_succ,
      ofAdd_add, mul_comm]

/-- The length `|A|` of the source is the length of every positive word for `A`: every list `w` of
band letters whose product of band generators is `A` has `w.length = positiveLength A`. So the
least length that `positiveLength` takes agrees, on the positive braids, with the length of any
positive word, the printed `|A|` (words in the band generators being taken positive).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem length_eq_positiveLength_of_prod_eq {n : ℕ} {A : BraidGroup n}
    (w : List (BandLetter n)) (hw : (w.map bandGenerator).prod = A) :
    w.length = positiveLength A := by
  obtain ⟨f, hf⟩ := exists_hom_bandGenerator_eq_ofAdd_one n
  obtain ⟨w', hl, hw'⟩ := Nat.sInf_mem (⟨w.length, w, rfl, hw⟩ :
    {k | ∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = A}.Nonempty)
  have h1 := hom_prod_map_bandGenerator f hf w
  have h2 := hom_prod_map_bandGenerator f hf w'
  rw [hw] at h1
  rw [hw', h1] at h2
  have h3 : (w.length : ℤ) = w'.length := Multiplicative.ofAdd.injective h2
  rw [positiveLength, ← hl]
  exact_mod_cast h3

/-- Both directions of the value on the domain: there is a positive band word of length `k` for
`A` exactly when `A` is positive (`A ≥ e`) and `k = positiveLength A`. The printed `|A|` is the
length of a positive word for `A`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem exists_word_length_eq_iff {n : ℕ} (A : BraidGroup n) (k : ℕ) :
    (∃ w : List (BandLetter n), w.length = k ∧ (w.map bandGenerator).prod = A) ↔
      A ∈ bandPositive n ∧ k = positiveLength A := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    refine ⟨?_, length_eq_positiveLength_of_prod_eq w hw⟩
    rw [← hw]
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨a, rfl⟩
  · rintro ⟨hA, rfl⟩
    have hex : ∃ w : List (BandLetter n), (w.map bandGenerator).prod = A := by
      unfold bandPositive at hA
      induction hA using Submonoid.closure_induction with
      | mem s hs => obtain ⟨a, rfl⟩ := hs; exact ⟨[a], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        exact ⟨u ++ v, by simp⟩
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, length_eq_positiveLength_of_prod_eq w hw, hw⟩

/-- A positive braid of length `0` is `e`: if `A ≥ e` and `positiveLength A = 0` then `A = 1`.
This follows from the agreement of `positiveLength` with the length of every positive word for
`A`, the printed `|A|`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem eq_one_of_mem_bandPositive_of_positiveLength_eq_zero {n : ℕ} {A : BraidGroup n}
    (hA : A ∈ bandPositive n) (h0 : positiveLength A = 0) : A = 1 := by
  obtain ⟨w, hl, hw⟩ := (exists_word_length_eq_iff A 0).2 ⟨hA, h0.symm⟩
  rw [List.length_eq_zero_iff] at hl
  subst hl
  exact hw.symm

/-- The identity braid `e` has length `0`, the length of its empty positive word. This agrees
with the length `|A|` of a positive braid as defined by Birman–Ko–Lee.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem positiveLength_one {n : ℕ} : positiveLength (1 : BraidGroup n) = 0 :=
  (length_eq_positiveLength_of_prod_eq [] rfl).symm

/-- Outside the domain of the source: Birman–Ko–Lee define `|A|` only for positive braids
(`A ≥ e`). For a braid `A` that is not positive, `positiveLength A` takes the conventional
value `0`, which is also the value of `|e|`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 21, prose. -/
theorem positiveLength_of_not_mem_bandPositive {n : ℕ} {A : BraidGroup n}
    (hA : A ∉ bandPositive n) : positiveLength A = 0 := by
  rw [positiveLength]
  convert Nat.sInf_empty
  ext k
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact hA ((exists_word_length_eq_iff A k).1 h).1

end BraidGroup
