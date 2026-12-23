import Canon.Braid.OrthoschemeComplex
import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.Braid.DualGarside
import Canon.Lemmas.Links3.Garside.PermThree
import Canon.Lemmas.Links3.Garside.PositiveLength
import Canon.Published3.Garside.LengthOrder

/-!
# Tests of the prefix order and of increasing factorisations

* A length that satisfies the triangle inequality and vanishes only at the unit gives a partial
  order; the interval of a Coxeter group for the reflection length is that of this order.
* An element is below another one when a shortest word for the second begins with a shortest word
  for the first.
* Examples in the symmetric group of three letters, for the number of inversions and for the least
  number of transpositions.
-/

namespace Published3.LengthOrderSanity

section Order

variable {G : Type*} [Group G] {l : G → ℕ}

/-- The unit is below every element. -/
theorem one_prefixLE (h1 : l 1 = 0) (x : G) : PrefixLE l 1 x := by
  rw [PrefixLE, h1, inv_one, one_mul, zero_add]

/-- Every element is below itself. -/
theorem prefixLE_refl (h1 : l 1 = 0) (x : G) : PrefixLE l x x := by
  rw [PrefixLE, inv_mul_cancel, h1, add_zero]

/-- Two elements that are below each other are equal. -/
theorem prefixLE_antisymm (h0 : ∀ x, l x = 0 → x = 1) {x y : G} (hxy : PrefixLE l x y)
    (hyx : PrefixLE l y x) : x = y := by
  rw [PrefixLE] at hxy hyx
  exact inv_mul_eq_one.1 (h0 _ (by omega))

/-- The relation is transitive. -/
theorem prefixLE_trans (hmul : ∀ x y, l (x * y) ≤ l x + l y) {x y z : G} (hxy : PrefixLE l x y)
    (hyz : PrefixLE l y z) : PrefixLE l x z := by
  rw [PrefixLE] at *
  have h1 := hmul (x⁻¹ * y) (y⁻¹ * z)
  have h2 := hmul x (x⁻¹ * z)
  rw [mul_assoc, mul_inv_cancel_left] at h1
  rw [mul_inv_cancel_left] at h2
  omega

end Order

/-- The interval of a Coxeter group below an element, for the reflection length. -/
theorem prefixLE_reflectionLength {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u w : W) :
    PrefixLE (GarsideBaxter.reflectionLength cs) u w ↔ u ∈ GarsideBaxter.reflectionInterval cs w :=
  Iff.rfl

/-- On positive braids the prefix order of the dual Garside structure is the one of the length in
the band generators. -/
theorem prefixLE_wordLength_band {n : ℕ} {g h : Braid.BraidGroup n} (hg : g ∈ Braid.bandSubmonoid n)
    (hh : h ∈ Braid.bandSubmonoid n) :
    PrefixLE (FockGoncharov.wordLength (Braid.bandGenerators n)) g h ↔ Braid.dualPrefixLE g h :=
  PositiveLength.wordLength_add_eq_iff (e := Braid.BraidGroup.exponentSum n)
    (by rintro _ ⟨t, s, hts, rfl⟩; exact Braid.DualGarside.exponentSum_band hts) hg hh

section Words

variable {G : Type*} [Group G] {S : Set G}

theorem positiveLength_le {L : List G} (hL : ∀ t ∈ L, t ∈ S) :
    Garside.positiveLength S L.prod ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, hL, rfl⟩

theorem exists_shortest_word (hS : Submonoid.closure S = ⊤) (x : G) : ∃ L : List G,
    L.length = Garside.positiveLength S x ∧ (∀ t ∈ L, t ∈ S) ∧ L.prod = x := by
  obtain ⟨L, hL, hx⟩ := Submonoid.exists_list_of_mem_closure (hS ▸ Submonoid.mem_top x)
  exact Nat.sInf_mem (s := {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ y ∈ l, y ∈ S) ∧ l.prod = x})
    ⟨_, L, rfl, hL, hx⟩

/-- For the length of words in a generating set, `x` is below `y` when some shortest word for `y`
begins with a shortest word for `x`. -/
theorem prefixLE_positiveLength (hS : Submonoid.closure S = ⊤) (x y : G) :
    PrefixLE (Garside.positiveLength S) x y ↔ ∃ L L' : List G, (∀ t ∈ L ++ L', t ∈ S) ∧
      L.prod = x ∧ L.length = Garside.positiveLength S x ∧
        (L ++ L').prod = y ∧ (L ++ L').length = Garside.positiveLength S y := by
  constructor
  · intro h
    obtain ⟨L, hL, hLS, rfl⟩ := exists_shortest_word hS x
    obtain ⟨L', hL', hLS', hx⟩ := exists_shortest_word hS (L.prod⁻¹ * y)
    refine ⟨L, L', fun t ht => (List.mem_append.1 ht).elim (hLS t) (hLS' t), rfl, hL, ?_, ?_⟩
    · rw [List.prod_append, hx, mul_inv_cancel_left]
    · rw [List.length_append, hL, hL']
      exact h
  · rintro ⟨L, L', hS', rfl, hL, rfl, hy⟩
    have h1 : Garside.positiveLength S (L.prod⁻¹ * (L ++ L').prod) ≤ L'.length := by
      rw [List.prod_append, inv_mul_cancel_left]
      exact positiveLength_le fun t ht => hS' t (List.mem_append_right _ ht)
    obtain ⟨M, hM, hMS, hx⟩ := exists_shortest_word hS (L.prod⁻¹ * (L ++ L').prod)
    have h2 := positiveLength_le (L := L ++ M) fun t ht =>
      (List.mem_append.1 ht).elim (fun h => hS' t (List.mem_append_left _ h)) (hMS t)
    rw [List.prod_append, hx, mul_inv_cancel_left, List.length_append, hM] at h2
    rw [List.length_append] at hy
    exact le_antisymm (by omega) (by omega)

end Words

/-- The length is additive on a product of two factors when the first one is below the product. -/
theorem isLengthAdditive_pair {G R : Type*} [Group G] [AddMonoid R] (l : G → R) (x y : G) :
    IsLengthAdditive l [x, y] ↔ PrefixLE l x (x * y) := by
  rw [IsLengthAdditive, PrefixLE, inv_mul_cancel_left]
  simp [eq_comm]

/-- A word in the simple reflections of a Coxeter group is reduced when the length is additive on
it. -/
theorem isLengthAdditive_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) :
    IsLengthAdditive cs.length (ω.map cs.simple) ↔ cs.IsReduced ω := by
  have h : ((ω.map cs.simple).map cs.length).sum = ω.length := by
    simp [List.map_map, Function.comp_def]
  rw [IsLengthAdditive, h]
  rfl

section Perm

open Equiv PermThree

/-- For the number of inversions the first letter of a reduced word is below its product, and the
last one is not. -/
theorem prefixLE_inversions :
    PrefixLE inversions (swap 0 1) (swap 0 1 * swap 1 2) ∧
      ¬ PrefixLE inversions (swap 1 2) (swap 0 1 * swap 1 2) := by
  unfold PrefixLE
  decide

/-- For the number of transpositions all permutations but the other three-cycle are below a
three-cycle. -/
theorem prefixLE_transpositions (x : Perm (Fin 3)) :
    PrefixLE transpositions x (swap 0 1 * swap 1 2) ↔ x ≠ (swap 0 1 * swap 1 2)⁻¹ := by
  unfold PrefixLE
  revert x
  decide

/-- The number of inversions is additive on the longest permutation as a product of a three-cycle
and a transposition in one order, and not in the other. -/
theorem isLengthAdditive_inversions :
    IsLengthAdditive inversions [swap 0 1 * swap 1 2, swap 0 1] ∧
      ¬ IsLengthAdditive inversions [swap 0 1, swap 0 1 * swap 1 2] := by
  unfold IsLengthAdditive
  decide

/-- For the order `(0 1), (0 2), (1 2)` the three-cycle `(0 1) (1 2)` has one increasing
factorisation into transpositions. -/
theorem isIncreasingFactorization_iff (L : List (Perm (Fin 3))) :
    IsIncreasingFactorization transpositions {t | t.sign = -1} (fun x y => rank x < rank y)
      (swap 0 1 * swap 1 2) L ↔ L = [swap 0 1, swap 1 2] := by
  constructor
  · rintro ⟨hS, hprod, hadd, hr⟩
    have h1 : ∀ t : Perm (Fin 3), t.sign = -1 → transpositions t = 1 := by decide
    have h2 : (L.map transpositions).sum = L.length := by
      rw [List.map_congr_left fun t ht => h1 t (hS t ht)]
      simp
    rw [IsLengthAdditive, hprod, h2] at hadd
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (hadd.symm.trans (by decide))
    have h3 : ∀ x y : Perm (Fin 3), x.sign = -1 → x * y = swap 0 1 * swap 1 2 →
        rank x < rank y → x = swap 0 1 ∧ y = swap 1 2 := by decide
    obtain ⟨rfl, rfl⟩ := h3 x y (hS x (by simp)) (by simpa using hprod) (by simpa using hr)
    rfl
  · rintro rfl
    exact ⟨by simp, by simp, by unfold IsLengthAdditive; decide, by decide⟩

/-- When no order is asked for, the unit has only the empty factorisation of minimal length. -/
theorem isIncreasingFactorization_one (L : List (Perm (Fin 3))) :
    IsIncreasingFactorization transpositions {t | t.sign = -1} (fun _ _ => True) 1 L ↔
      L = [] := by
  constructor
  · rintro ⟨hS, hprod, hadd, -⟩
    have h1 : ∀ t : Perm (Fin 3), t.sign = -1 → transpositions t = 1 := by decide
    rw [IsLengthAdditive, hprod, List.map_congr_left fun t ht => h1 t (hS t ht)] at hadd
    have h2 := hadd.symm.trans (show transpositions 1 = 0 from rfl)
    exact List.length_eq_zero_iff.1 (by simpa using h2)
  · rintro rfl
    exact ⟨by simp, rfl, rfl, .nil⟩

end Perm

end Published3.LengthOrderSanity
