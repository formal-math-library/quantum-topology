import Canon.Topology.Knot.FiniteType.StringLink
import Canon.GroupTheory.FreeGroup.Magnus

noncomputable section

namespace FreeGroup.StringLinkFurtherChecks

open FreeAlgebra

variable {ι : Type*} [DecidableEq ι]

/-- The coefficient of `X_j^r` in `M(x_j) = 1 + X_j` (`b = true`) or in
`M(x_j⁻¹) = 1 - X_j + X_j² - ⋯` (`b = false`).
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
def letterCoeff (b : Bool) (r : ℕ) : ℤ := if b then (if r ≤ 1 then 1 else 0) else (-1) ^ r

/-- `M(x_j^{±1})` cut after degree `n + 1`, as an element of `ℤ⟨X⟩`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
def letterPoly (n : ℕ) (j : ι) (b : Bool) : FreeAlgebra ℤ ι :=
  ∑ r ∈ Finset.range (n + 2), letterCoeff b r • FreeAlgebra.ι ℤ j ^ r

/-- The product of the cut letters of a word, a lift of the truncation of its Magnus expansion.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
def wordPoly (n : ℕ) (L : List (ι × Bool)) : FreeAlgebra ℤ ι :=
  (L.map fun x => letterPoly n x.1 x.2).prod

omit [DecidableEq ι] in
/-- The coefficient of a product of `ℤ[FreeMonoid ι]` at a word: the sum over the cuts of the word.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem coeff_mul_ofList (x y : MonoidAlgebra ℤ (FreeMonoid ι)) (J : List ι) :
    (x * y).coeff (FreeMonoid.ofList J) = ∑ r ∈ Finset.range (J.length + 1),
      x.coeff (FreeMonoid.ofList (J.take r)) * y.coeff (FreeMonoid.ofList (J.drop r)) := by
  classical
  rw [MonoidAlgebra.coeff_mul_antidiag x y _ ((Finset.range (J.length + 1)).image
    fun r => (FreeMonoid.ofList (J.take r), FreeMonoid.ofList (J.drop r)))]
  · rw [Finset.sum_image]
    intro r hr s hs h
    have h1 := congrArg (fun p => (FreeMonoid.toList p.1).length) h
    simp only [FreeMonoid.toList_ofList, List.length_take] at h1
    simp only [Finset.mem_coe, Finset.mem_range] at hr hs
    omega
  · rintro ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨r, -, rfl, rfl⟩
      rw [← FreeMonoid.ofList_append, List.take_append_drop]
    · intro h
      have h' : x.toList ++ y.toList = J := by
        rw [← FreeMonoid.toList_mul, h, FreeMonoid.toList_ofList]
      refine ⟨x.toList.length, ?_, ?_, ?_⟩
      · rw [← h', List.length_append]; omega
      · rw [← h', List.take_left, FreeMonoid.ofList_toList]
      · rw [← h', List.drop_left, FreeMonoid.ofList_toList]

omit [DecidableEq ι] in
/-- `x_j^r` is the word of `r` letters `j`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem of_pow (j : ι) (r : ℕ) :
    FreeMonoid.of j ^ r = FreeMonoid.ofList (List.replicate r j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', ih, List.replicate_succ, ← FreeMonoid.ofList_singleton,
      ← FreeMonoid.ofList_append, List.singleton_append]

/-- The coefficient of the cut letter `M(x_j^{±1})` at a word `K` of length `< n + 2`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem coeff_letterPoly (n : ℕ) (j : ι) (b : Bool) (K : List ι) (hK : K.length < n + 2) :
    (equivMonoidAlgebraFreeMonoid (letterPoly n j b)).coeff (FreeMonoid.ofList K) =
      if K.all (fun i => decide (i = j)) then letterCoeff b K.length else 0 := by
  have hι : equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℤ j) =
      MonoidAlgebra.single (FreeMonoid.of j) (1 : ℤ) := by
    simp only [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply, AlgEquiv.ofAlgHom_apply,
      lift_ι_apply]
  simp only [letterPoly, map_sum, map_zsmul, map_pow, hι, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, of_pow]
  rw [Finset.sum_eq_single K.length]
  · by_cases hall : K.all (fun i => decide (i = j)) = true
    · have hK' : List.replicate K.length j = K := by
        refine (List.eq_replicate_iff.2 ⟨rfl, fun i hi => ?_⟩).symm
        simpa only [decide_eq_true_eq] using List.all_eq_true.1 hall i hi
      simp only [hK', Finsupp.single_eq_same, Int.zsmul_eq_mul, mul_one, hall, ↓reduceIte]
    · have hK' : FreeMonoid.ofList (List.replicate K.length j) ≠ FreeMonoid.ofList K := by
        intro h
        apply hall
        have h2 : List.replicate K.length j = K := h
        rw [← h2]
        simp only [List.all_replicate, List.length_eq_zero_iff, decide_true, ite_self]
      simp only [ne_eq, hK', not_false_eq_true, Finsupp.single_eq_of_ne', Int.zsmul_eq_mul,
        mul_zero, hall, Bool.false_eq_true, ↓reduceIte]
  · intro r _ hr
    have : FreeMonoid.ofList (List.replicate r j) ≠ FreeMonoid.ofList K := by
      intro h
      have h2 := congrArg List.length (show List.replicate r j = K from h)
      simp only [List.length_replicate] at h2
      exact hr h2
    simp only [ne_eq, this, not_false_eq_true, Finsupp.single_eq_of_ne', Int.zsmul_eq_mul,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hK) h

/-- The coefficient of `wordPoly n L` at every word `J` with `|J| < n` is `magnusWordCoeff L J`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem coeff_wordPoly (n : ℕ) (L : List (ι × Bool)) (J : List ι) (hJ : J.length < n) :
    (equivMonoidAlgebraFreeMonoid (wordPoly n L)).coeff (FreeMonoid.ofList J) =
      magnusWordCoeff L J := by
  induction L generalizing J with
  | nil =>
    classical
    rw [wordPoly, List.map_nil, List.prod_nil, _root_.map_one, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, magnusWordCoeff]
    by_cases h : J = []
    · subst h
      rw [if_pos (rfl : ([] : List ι) = [])]
      exact if_pos rfl
    · have : (1 : FreeMonoid ι) ≠ FreeMonoid.ofList J := fun h' => h (congrArg FreeMonoid.toList
        h').symm
      rw [if_neg this, if_neg h]
  | cons x L ih =>
    obtain ⟨j, b⟩ := x
    simp only [wordPoly, List.map_cons, List.prod_cons] at ih ⊢
    rw [_root_.map_mul, coeff_mul_ofList, magnusWordCoeff, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [coeff_letterPoly n j b _ (by simp only [List.length_take, inf_lt_iff]; omega),
      ih _ (by simp only [List.length_drop]; omega), List.length_take,
      min_eq_left (by omega)]
    unfold letterCoeff
    split_ifs <;> simp only [one_mul, zero_mul, Int.reduceNeg]

omit [DecidableEq ι] in
/-- The class of `M(x_j^{±1})` modulo `J^n` is that of the cut letter.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.8, p. 355.
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem mk_letterPoly (n : ℕ) (j : ι) (b : Bool) :
    Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n) (letterPoly n j b) =
      ((magnusExpansion ℤ ι (FreeGroup.mk [(j, b)]) : FreeAlgebra.completion ℤ ι) :
        ∀ k, FreeAlgebra.Truncation ℤ ι k) n := by
  have hx : FreeAlgebra.ι ℤ j ∈ FreeAlgebra.augmentationIdeal ℤ ι := by
    simp only [RingHom.mem_ker, FreeAlgebra.algebraMapInv, FreeAlgebra.lift_ι_apply,
      Pi.zero_apply]
  rw [magnusExpansion, FreeGroup.lift_mk]
  cases b with
  | true =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true]
    have : letterPoly n j true = 1 + FreeAlgebra.ι ℤ j := by
      rw [letterPoly, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [letterCoeff, ↓reduceIte, add_comm, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_smul, Finset.mem_range, implies_true,
        Finset.sum_eq_zero, zero_add, Std.le_refl, pow_one, one_smul, add_zero, zero_le, pow_zero]
    rw [this]
    rfl
  | false =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_false]
    show _ = Ideal.Quotient.mk _ (∑ r ∈ Finset.range n, (-FreeAlgebra.ι ℤ j) ^ r)
    rw [letterPoly, Finset.sum_range_succ, Finset.sum_range_succ, _root_.map_add, _root_.map_add]
    have h1 : Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n)
        (letterCoeff false n • FreeAlgebra.ι ℤ j ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.smul_of_tower_mem _ _ (Ideal.pow_mem_pow hx n))
    have h2 : Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n)
        (letterCoeff false (n + 1) • FreeAlgebra.ι ℤ j ^ (n + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.smul_of_tower_mem _ _
        (by rw [pow_succ]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)))
    rw [h1, h2, add_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [letterCoeff, if_neg Bool.false_ne_true, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, neg_pow (FreeAlgebra.ι ℤ j)]

omit [DecidableEq ι] in
/-- The class of `M(L)` modulo `J^n` is that of `wordPoly n L`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.8, p. 355.
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem mk_wordPoly (n : ℕ) (L : List (ι × Bool)) :
    Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n) (wordPoly n L) =
      ((magnusExpansion ℤ ι (FreeGroup.mk L) : FreeAlgebra.completion ℤ ι) :
        ∀ k, FreeAlgebra.Truncation ℤ ι k) n := by
  induction L with
  | nil =>
    simp only [wordPoly, List.map_nil, List.prod_nil, _root_.map_one]
    rw [← FreeGroup.one_eq_mk, _root_.map_one]
    rfl
  | cons x L ih =>
    obtain ⟨j, b⟩ := x
    have hL : FreeGroup.mk ((j, b) :: L) = FreeGroup.mk [(j, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    simp only [wordPoly, List.map_cons, List.prod_cons] at ih ⊢
    rw [_root_.map_mul, ih, mk_letterPoly, hL, _root_.map_mul]
    rfl

end FreeGroup.StringLinkFurtherChecks

namespace FreeGroup

/-- Agreement of `magnusWordCoeff` with the Magnus expansion `magnusExpansion ℤ ι`: for every word
`L` and every `n`, the class of `M(L)` modulo `J^n` has a lift `a ∈ ℤ⟨X⟩` whose coefficient at
`X_J` is `magnusWordCoeff L J` for every `J` with `|J| < n`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem exists_magnusExpansion_coeff_eq_magnusWordCoeff {ι : Type*} [DecidableEq ι]
    (L : List (ι × Bool)) (n : ℕ) :
    ∃ a : FreeAlgebra ℤ ι,
      Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n) a =
        ((magnusExpansion ℤ ι (FreeGroup.mk L) : FreeAlgebra.completion ℤ ι) :
          ∀ k, FreeAlgebra.Truncation ℤ ι k) n ∧
      ∀ J : List ι, J.length < n →
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff (FreeMonoid.ofList J) =
          magnusWordCoeff L J :=
  ⟨StringLinkFurtherChecks.wordPoly n L, StringLinkFurtherChecks.mk_wordPoly n L,
    fun J hJ => StringLinkFurtherChecks.coeff_wordPoly n L J hJ⟩

/-- Agreement of `magnusCoeff` with the Magnus expansion: for `w ∈ F(ι)` and every `n`, the class
of `M(w)` modulo `J^n` has a lift whose coefficient at `X_J` is `magnusCoeff J w`, `|J| < n`.
See more: ohtsuki-problems-invariants, §2.6, unnumbered (M. Polyak).
Catalogue: qt-con-milnor-s-mu-invariant. -/
theorem exists_magnusExpansion_coeff_eq_magnusCoeff {ι : Type*} [DecidableEq ι]
    (w : FreeGroup ι) (n : ℕ) :
    ∃ a : FreeAlgebra ℤ ι,
      Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ ι ^ n) a =
        ((magnusExpansion ℤ ι w : FreeAlgebra.completion ℤ ι) :
          ∀ k, FreeAlgebra.Truncation ℤ ι k) n ∧
      ∀ J : List ι, J.length < n →
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff (FreeMonoid.ofList J) =
          magnusCoeff J w := by
  have h := exists_magnusExpansion_coeff_eq_magnusWordCoeff w.toWord n
  rwa [FreeGroup.mk_toWord] at h

end FreeGroup
