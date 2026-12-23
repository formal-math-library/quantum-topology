import Canon.Lemmas.StrandChord.ChordSum
import Canon.Published2.LinkingWeights

/-!
# Tests for the weight systems of the linking number and of the triple linking number

The weight systems of the linking numbers see one chord each, and all weight systems of degree one
are their linear combinations. The weight system of the triple linking number has the values of its
definition on two stacked chords. It is zero on a chord with both ends on one strand and on a chord
with an end on a fourth strand. The sum of the two for `μ(ij;k)` and `μ(ji;k)` belongs to the
product of the linking numbers of `k` with `i` and `j`.
-/

namespace Published2.LinkingWeights.Tests

open StrandChord Diagram

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The chord diagram with one chord, which joins the strands `a` and `b`. -/
noncomputable abbrev single (a b : Fin m) : ChordAlgebra.degreePart R (Fin m) 1 :=
  ⟨ChordAlgebra.of R (Fin m) (chord a b), ChordAlgebra.of_chord_mem_degreePart R a b⟩

theorem stacked_mem (a b c d : Fin m) :
    ChordAlgebra.of R (Fin m) (chord a b) * ChordAlgebra.of R (Fin m) (chord c d) ∈
      ChordAlgebra.degreePart R (Fin m) 2 := by
  rw [← one_add_one_eq_two]
  exact SetLike.mul_mem_graded (ChordAlgebra.of_chord_mem_degreePart R a b)
      (ChordAlgebra.of_chord_mem_degreePart R c d)

/-- The chord diagram in which the chord from `a` to `b` is stacked on the chord from `c` to `d`. -/
noncomputable abbrev stacked (a b c d : Fin m) : ChordAlgebra.degreePart R (Fin m) 2 :=
  ⟨ChordAlgebra.of R (Fin m) (chord a b) * ChordAlgebra.of R (Fin m) (chord c d),
    stacked_mem R a b c d⟩

/-- The linking number of `i` and `j` sees the chord that joins `i` and `j`. -/
theorem linkingWeight_single (i j : Fin m) : linkingWeight R i j (single R i j) = 1 := by
  rw [linkingWeight, LinearMap.comp_apply, Submodule.subtype_apply, ChordAlgebra.liftLinear_of,
    if_pos rfl]

/-- The linking number of `i` and `j` does not see the other chords. -/
theorem linkingWeight_single_of_ne {i j a b : Fin m} (h : s(a, b) ≠ s(i, j)) :
    linkingWeight R i j (single R a b) = 0 := by
  rw [linkingWeight, LinearMap.comp_apply, Submodule.subtype_apply, ChordAlgebra.liftLinear_of,
    if_neg]
  have key : ∀ c d : Fin m, (chord c d).chords.image (Sym2.map Prod.fst) = {s(c, d)} := by
    intro c d
    by_cases hcd : c = d
    · rw [hcd, chords_chord_same, Finset.image_singleton, Sym2.map_mk]
    · rw [chords_chord hcd, Finset.image_singleton, Sym2.map_mk]
  intro h'
  exact h (Finset.singleton_injective ((key a b).symm.trans (h' ▸ key i j)))

/-- The linking number of `i` and `j` sees the chord between `i` and `j` and no other. -/
theorem linkingWeight_chord (i j a b : Fin m) (x : ChordAlgebra.degreePart R (Fin m) 1)
    (hx : x = ChordAlgebra.of R (Fin m) (chord a b)) :
    linkingWeight R i j x = if s(a, b) = s(i, j) then 1 else 0 := by
  have e : x = single R a b := Subtype.ext hx
  rw [e]
  split_ifs with h
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact linkingWeight_single R _ _
    · by_cases hab : a = b
      · exact hab ▸ linkingWeight_single R _ _
      · refine (congrArg _ (Subtype.ext ?_)).trans (linkingWeight_single R _ _)
        exact congrArg (ChordAlgebra.of R (Fin m)) (chord_comm hab)
  · exact linkingWeight_single_of_ne R h

/-- The weight systems of degree one are the linear combinations of those of the linking numbers:
each is determined by its values on the diagrams with one chord. -/
theorem eq_sum_linkingWeight (w : ChordAlgebra.degreePart R (Fin m) 1 →ₗ[R] R) :
    w = ∑ p : {p : Fin m × Fin m // p.1 ≤ p.2},
      w (single R p.1.1 p.1.2) • linkingWeight R p.1.1 p.1.2 := by
  have key : ∀ a b : Fin m, a ≤ b → w (single R a b) =
      (∑ p : {p : Fin m × Fin m // p.1 ≤ p.2},
        w (single R p.1.1 p.1.2) • linkingWeight R p.1.1 p.1.2) (single R a b) := by
    intro a b hab
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨(a, b), hab⟩]
    · rw [LinearMap.smul_apply, linkingWeight_single, smul_eq_mul, mul_one]
    · rintro ⟨⟨c, d⟩, hcd⟩ - hne
      rw [LinearMap.smul_apply, linkingWeight_single_of_ne, smul_zero]
      intro h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
    · exact fun h => absurd (Finset.mem_univ _) h
  refine LinearMap.ext fun ⟨x, hx⟩ => ?_
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨a, b, rfl⟩ := exists_eq_chord_of_degree_eq_one hD
    rcases le_total a b with hab | hab
    · exact key a b hab
    · by_cases h : a = b
      · exact key a b h.le
      · have e : single R a b = single R b a :=
          Subtype.ext (congrArg (ChordAlgebra.of R (Fin m)) (chord_comm h))
        exact (congrArg w e).trans ((key b a hab).trans (congrArg _ e.symm))
  | zero => exact (map_zero w).trans (map_zero _).symm
  | add x y hx hy hx' hy' =>
    exact (map_add w ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ _ hx' hy').trans (map_add _ _ _).symm)
  | smul r x hx hx' =>
    exact (map_smul w r ⟨x, hx⟩).trans ((congrArg _ hx').trans (map_smul _ r (⟨x, hx⟩ :
      ChordAlgebra.degreePart R (Fin m) 1)).symm)

section Triple

variable {i j k : Fin m} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)

include hij hki hkj in
/-- The value of the weight system of the triple linking number on two stacked chords. -/
theorem tripleLinkingWeight_stacked (a b c d : Fin 3) :
    tripleLinkingWeight R i j k
        (stacked R (![k, i, j] a) (![k, i, j] b) (![k, i, j] c) (![k, i, j] d)) =
      ((braidWeight (chord a b * chord c d) : ℤ) : R) := by
  have hv : Function.Injective ![k, i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hf : (![some k, some i, some j] : Fin 3 → Option (Fin m)) =
      fun a => some ((![k, i, j] : Fin 3 → Fin m) a) := funext fun a => by fin_cases a <;> rfl
  have hfil : ∀ a, (Finset.univ.filter fun b : Fin 3 => some ((![k, i, j] : Fin 3 → Fin m) b) =
      some (![k, i, j] a)) = {a} := fun a => by
    ext b
    simp [hv.eq_iff]
  have hp : ∀ a b, ChordAlgebra.pull R ![some k, some i, some j]
      (ChordAlgebra.of R (Fin m) (chord (![k, i, j] a) (![k, i, j] b))) =
        ChordAlgebra.of R (Fin 3) (chord a b) := fun a b => by
    rw [hf]
    by_cases hab : a = b
    · rw [hab, ChordAlgebra.pull_of_chord_self, hfil, Finset.sum_singleton, Finset.sum_singleton]
    · rw [ChordAlgebra.pull_of_chord R _ fun h => hab (hv h), hfil, hfil, Finset.sum_singleton,
        Finset.sum_singleton]
  rw [tripleLinkingWeight, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, map_mul, hp, hp, ← map_mul, ChordAlgebra.liftLinear_of]
  simp only [braidWeight, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_neg, Int.cast_zero]

include hij hki hkj in
/-- The triple linking number sees the three stacked pairs of its definition. -/
theorem tripleLinkingWeight_pairs (x : ChordAlgebra.degreePart R (Fin m) 2) :
    (x = ChordAlgebra.of R (Fin m) (chord k i * chord i j) → tripleLinkingWeight R i j k x = 1) ∧
      (x = ChordAlgebra.of R (Fin m) (chord k j * chord i j) →
        tripleLinkingWeight R i j k x = -1) ∧
      (x = ChordAlgebra.of R (Fin m) (chord k j * chord k i) →
        tripleLinkingWeight R i j k x = 1) := by
  have h := tripleLinkingWeight_stacked R hij hki hkj
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · have e : x = stacked R k i i j := Subtype.ext (hx.trans (map_mul _ _ _))
    rw [e]
    exact (h 0 1 1 2).trans ((congrArg Int.cast (by decide : _ = (1 : ℤ))).trans Int.cast_one)
  · have e : x = stacked R k j i j := Subtype.ext (hx.trans (map_mul _ _ _))
    rw [e]
    exact (h 0 2 1 2).trans ((congrArg Int.cast (by decide : _ = (-1 : ℤ))).trans (by simp))
  · have e : x = stacked R k j k i := Subtype.ext (hx.trans (map_mul _ _ _))
    rw [e]
    exact (h 0 2 0 1).trans ((congrArg Int.cast (by decide : _ = (1 : ℤ))).trans Int.cast_one)

include hij hki hkj in
/-- A chord from `i` to `j` above all others does not count: the longitude of `k` is read in the
meridians at the bottom, which such a chord does not change. -/
theorem tripleLinkingWeight_top (c d : Fin 3) : tripleLinkingWeight R i j k
    (stacked R i j (![k, i, j] c) (![k, i, j] d)) = 0 := by
  have h : ∀ c d : Fin 3, braidWeight (chord 1 2 * chord c d) = 0 := by decide
  refine (tripleLinkingWeight_stacked R hij hki hkj 1 2 c d).trans ?_
  rw [h, Int.cast_zero]

include hij hki hkj in
/-- A diagram with a chord that has both ends on one strand has the value zero: the triple linking
number does not change when a strand crosses itself. -/
theorem tripleLinkingWeight_self (a c d : Fin 3) :
    tripleLinkingWeight R i j k
        (stacked R (![k, i, j] a) (![k, i, j] a) (![k, i, j] c) (![k, i, j] d)) = 0 ∧
      tripleLinkingWeight R i j k
        (stacked R (![k, i, j] c) (![k, i, j] d) (![k, i, j] a) (![k, i, j] a)) = 0 := by
  have h : ∀ a c d : Fin 3, braidWeight (chord a a * chord c d) = 0 ∧
      braidWeight (chord c d * chord a a) = 0 := by decide
  refine ⟨(tripleLinkingWeight_stacked R hij hki hkj a a c d).trans ?_,
    (tripleLinkingWeight_stacked R hij hki hkj c d a a).trans ?_⟩
  · rw [(h a c d).1, Int.cast_zero]
  · rw [(h a c d).2, Int.cast_zero]

include hij hki hkj in
/-- The sum of the weight systems of `μ(ij;k)` and of `μ(ji;k)` is the one of the product of the
linking numbers of `k` with `i` and with `j`. -/
theorem tripleLinkingWeight_add (a b c d : Fin 3) :
    tripleLinkingWeight R i j k
          (stacked R (![k, i, j] a) (![k, i, j] b) (![k, i, j] c) (![k, i, j] d)) +
        tripleLinkingWeight R j i k
          (stacked R (![k, i, j] a) (![k, i, j] b) (![k, i, j] c) (![k, i, j] d)) =
      linkingWeight R k i (single R (![k, i, j] a) (![k, i, j] b)) *
          linkingWeight R k j (single R (![k, i, j] c) (![k, i, j] d)) +
        linkingWeight R k j (single R (![k, i, j] a) (![k, i, j] b)) *
          linkingWeight R k i (single R (![k, i, j] c) (![k, i, j] d)) := by
  have hv : Function.Injective ![k, i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hl : ∀ e a b : Fin 3, e ≠ 0 →
      linkingWeight R k (![k, i, j] e) (single R (![k, i, j] a) (![k, i, j] b)) =
        ((if s(a, b) = s(0, e) then 1 else 0 : ℤ) : R) := by
    intro e a b he
    have hk : k ≠ ![k, i, j] e := fun h => he (hv (a₁ := 0) h).symm
    by_cases h : s(a, b) = s(0, e)
    · rw [if_pos h, Int.cast_one]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact linkingWeight_single R _ _
      · refine (congrArg _ (Subtype.ext ?_)).trans (linkingWeight_single R _ _)
        exact congrArg (ChordAlgebra.of R (Fin m)) (chord_comm hk.symm)
    · rw [if_neg h, Int.cast_zero]
      exact linkingWeight_single_of_ne R fun h' => h (Sym2.map.injective hv h')
  have hs : ∀ a, (![k, i, j] : Fin 3 → Fin m) a = ![k, j, i] (Equiv.swap 1 2 a) := by
    intro a
    fin_cases a <;> rfl
  have key : ∀ a b c d : Fin 3, braidWeight (chord a b * chord c d) +
      braidWeight (chord (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) *
        chord (Equiv.swap 1 2 c) (Equiv.swap 1 2 d)) =
      (if s(a, b) = s(0, 1) then 1 else 0 : ℤ) * (if s(c, d) = s(0, 2) then 1 else 0) +
        (if s(a, b) = s(0, 2) then 1 else 0) * (if s(c, d) = s(0, 1) then 1 else 0) := by
    decide +kernel
  have h1 := hl 1 a b (by decide)
  have h2 := hl 2 c d (by decide)
  have h3 := hl 2 a b (by decide)
  have h4 := hl 1 c d (by decide)
  have h5 := tripleLinkingWeight_stacked R hij.symm hkj hki (Equiv.swap 1 2 a) (Equiv.swap 1 2 b)
    (Equiv.swap 1 2 c) (Equiv.swap 1 2 d)
  simp only [← hs] at h5
  refine (congrArg₂ _ (tripleLinkingWeight_stacked R hij hki hkj a b c d) h5).trans (Eq.trans ?_
    (congrArg₂ _ (congrArg₂ _ h1 h2) (congrArg₂ _ h3 h4)).symm)
  exact_mod_cast congrArg (Int.cast : ℤ → R) (key a b c d)

/-- A diagram with an end of a chord on a fourth strand has the value zero. -/
theorem tripleLinkingWeight_fourth {l : Fin m} (hl : ∀ a : Fin 3, ![k, i, j] a ≠ l)
    (a c d : Fin m) : tripleLinkingWeight R i j k (stacked R l a c d) = 0 ∧
      tripleLinkingWeight R i j k (stacked R c d l a) = 0 := by
  have hfil : (Finset.univ.filter fun b : Fin 3 =>
      (![some k, some i, some j] : Fin 3 → Option (Fin m)) b = some l) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun b _ hb => ?_
    fin_cases b
    exacts [hl 0 (Option.some_injective _ hb), hl 1 (Option.some_injective _ hb),
      hl 2 (Option.some_injective _ hb)]
  have hp : ChordAlgebra.pull R ![some k, some i, some j]
      (ChordAlgebra.of R (Fin m) (chord l a)) = 0 := by
    by_cases ha : l = a
    · rw [← ha, ChordAlgebra.pull_of_chord_self, hfil, Finset.sum_empty]
    · rw [ChordAlgebra.pull_of_chord R _ ha, hfil, Finset.sum_empty]
  constructor <;>
  rw [tripleLinkingWeight, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, map_mul, hp]
  · rw [zero_mul, map_zero]
  · rw [mul_zero, map_zero]

end Triple

end Published2.LinkingWeights.Tests
