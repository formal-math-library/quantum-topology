import Canon.Lemmas.Checks.KZCoefficients.MultiIndices
import Canon.Lemmas.KZ.WordCoeff
import Canon.Published2.KZAssociator

/-!
# Tests for the coefficients of the Knizhnik–Zamolodchikov associator

The divergent words are those that begin with `B` or end in `A`; the non-empty convergent words
correspond one to one to the exponents at which the series of a multiple zeta value converges, and
the exponents of a word are those of its lengths of blocks. The regularisation sends the divergent
words to zero, is idempotent, leaves the associator as it is, takes `A B` to `A B - B A`, and is the
map of the library that does the same with polynomials in one variable over polynomials in the
other. The numbers `coeff w` are the coefficients of the associator `KZ.phi`, the ratio of two
solutions of the Knizhnik–Zamolodchikov equation: `1` for the empty word, `0` for a letter, and
`-ζ(2)` and `ζ(2)` for `A B` and `B A`.
-/

namespace Published2.KZAssociator.Sanity

open FreeAlgebra TensorProduct

section Convergent

/-- The empty word is convergent. -/
theorem isConvergent_one : IsConvergent 1 :=
  Or.inl rfl

/-- The word `A B` is convergent. -/
theorem isConvergent_zero_one : IsConvergent (FreeMonoid.of 0 * FreeMonoid.of 1) :=
  Or.inr ⟨1, by rw [mul_one]⟩

/-- The convergent words are the convergent monomials of the library. -/
theorem isConvergent_iff (w : FreeMonoid (Fin 2)) :
    IsConvergent w ↔ NoncommPowerSeries.IsConvergentMonomial w := by
  refine or_congr Iff.rfl ⟨?_, fun ⟨h0, h1⟩ => ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.getLast?_concat]
  · obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.1 h1
    rcases v with _ | ⟨x, v⟩
    · rw [hv] at h0
      simp at h0
    · rw [hv] at h0
      have hx : x = 0 := by simpa using h0
      exact ⟨FreeMonoid.ofList v, FreeMonoid.toList.injective (by rw [hv, hx]; rfl)⟩

/-- A word is divergent exactly when it begins with `B` or ends in `A`. -/
theorem not_isConvergent_iff (w : FreeMonoid (Fin 2)) :
    ¬IsConvergent w ↔ (∃ v, w = FreeMonoid.of 1 * v) ∨ ∃ v, w = v * FreeMonoid.of 0 := by
  rw [isConvergent_iff]
  constructor
  · intro h
    rcases w with _ | ⟨i, w⟩
    · exact absurd (Or.inl rfl) h
    · rcases List.eq_nil_or_concat' w with rfl | ⟨v, j, rfl⟩
      · fin_cases i
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
      · fin_cases i
        · fin_cases j
          · exact Or.inr ⟨FreeMonoid.ofList (0 :: v), rfl⟩
          · refine absurd (Or.inr ⟨rfl, ?_⟩) h
            exact List.getLast?_concat (l := 0 :: v)
        · exact Or.inl ⟨_, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩) (h | h)
    · simpa using congrArg FreeMonoid.length h
    · exact absurd h.1 (by simp)
    · simpa using congrArg FreeMonoid.length h
    · exact absurd h.2 (by simp)

end Convergent

section Exponents

/-- The letters of a power of a letter. -/
theorem toList_of_pow (i : Fin 2) (k : ℕ) : (FreeMonoid.of i ^ k).toList = List.replicate k i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', FreeMonoid.toList_of_mul, ih, List.replicate_succ]

/-- A factor `A ^ k B` in front of a word adds the exponent `k + 1` at the end. -/
theorem zetaIndex_pow_mul_mul (k : ℕ) (w : FreeMonoid (Fin 2)) :
    zetaIndex (FreeMonoid.of 0 ^ k * (FreeMonoid.of 1 * w)) = zetaIndex w ++ [k + 1] := by
  rw [zetaIndex, FreeMonoid.toList_mul, FreeMonoid.toList_of_mul, toList_of_pow,
    List.splitOn_append_cons_self_of_not_mem (by simp),
    List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons, List.reverse_cons,
    List.length_replicate]
  rfl

/-- The empty word has no exponents. -/
theorem zetaIndex_one : zetaIndex 1 = [] :=
  rfl

/-- The word `A ^ k B` belongs to the zeta value at `k + 1`. -/
theorem zetaIndex_pow_mul (k : ℕ) : zetaIndex (FreeMonoid.of 0 ^ k * FreeMonoid.of 1) = [k + 1] :=
  zetaIndex_pow_mul_mul k 1

/-- The exponents of the word `A A B B A B`. -/
theorem zetaIndex_example : zetaIndex (FreeMonoid.ofList [0, 0, 1, 1, 0, 1]) = [2, 1, 3] := by
  decide

/-- The exponents of the word `A ^ p₁ B ^ q₁ ⋯ A ^ pₗ B ^ qₗ`. -/
theorem zetaIndex_blocks (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, 0 < x.2) :
    zetaIndex (L.map fun x => FreeMonoid.of 0 ^ x.1 * FreeMonoid.of 1 ^ x.2).prod =
      (L.map fun x => List.replicate (x.2 - 1) 1 ++ [x.1 + 1]).reverse.flatten := by
  have hB : ∀ q w, zetaIndex (FreeMonoid.of 1 ^ q * w) = zetaIndex w ++ List.replicate q 1 := by
    intro q w
    induction q with
    | zero => rw [pow_zero, one_mul, List.replicate_zero, List.append_nil]
    | succ q ih =>
      have h := zetaIndex_pow_mul_mul 0 (FreeMonoid.of 1 ^ q * w)
      rw [pow_zero, one_mul, ih] at h
      rw [pow_succ', mul_assoc, h, List.append_assoc, List.replicate_succ']
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (hL x List.mem_cons_self).ne'
    rw [List.map_cons, List.prod_cons, hq, pow_succ', mul_assoc, mul_assoc, zetaIndex_pow_mul_mul,
      hB, ih fun y hy => hL y (List.mem_cons_of_mem x hy), List.map_cons, List.reverse_cons,
      List.flatten_append]
    simp [hq]

/-- The exponents of a product of factors `A ^ k B`. -/
theorem zetaIndex_prod (M : List ℕ) :
    zetaIndex (M.map fun k => FreeMonoid.of 0 ^ k * FreeMonoid.of 1).prod =
      (M.map (· + 1)).reverse := by
  induction M with
  | nil => rfl
  | cons k M ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, zetaIndex_pow_mul_mul, ih, List.map_cons,
      List.reverse_cons]

/-- A word ends in `B` exactly when it is a non-empty product of factors `A ^ k B`. -/
theorem exists_eq_mul_of_one_iff (w : FreeMonoid (Fin 2)) : (∃ u, w = u * FreeMonoid.of 1) ↔
    ∃ k M, w = ((k :: M).map fun k => FreeMonoid.of (0 : Fin 2) ^ k * FreeMonoid.of 1).prod := by
  constructor
  · rintro ⟨u, rfl⟩
    induction u using FreeMonoid.inductionOn' with
    | one => exact ⟨0, [], by simp⟩
    | of_mul i u ih =>
      obtain ⟨k, M, h⟩ := ih
      rw [mul_assoc, h]
      fin_cases i
      · exact ⟨k + 1, M, by simp [pow_succ', mul_assoc]⟩
      · exact ⟨0, k :: M, by simp⟩
  · rintro ⟨k, M, rfl⟩
    induction M generalizing k with
    | nil => exact ⟨FreeMonoid.of 0 ^ k, by simp⟩
    | cons j M ih =>
      obtain ⟨u, h⟩ := ih j
      rw [List.map_cons, List.prod_cons, h]
      exact ⟨_, (mul_assoc _ _ _).symm⟩

/-- A word is convergent and not empty exactly when it is a product of factors `A ^ k B` of which
the first has a positive exponent `k`. -/
theorem isConvergent_and_ne_one_iff (w : FreeMonoid (Fin 2)) : IsConvergent w ∧ w ≠ 1 ↔ ∃ k M,
    w = (((k + 1) :: M).map fun k => FreeMonoid.of (0 : Fin 2) ^ k * FreeMonoid.of 1).prod := by
  have h : ∀ k M,
      (((k + 1) :: M).map fun k => FreeMonoid.of (0 : Fin 2) ^ k * FreeMonoid.of 1).prod =
        FreeMonoid.of 0 * ((k :: M).map fun k => FreeMonoid.of 0 ^ k * FreeMonoid.of 1).prod :=
    fun k M => by simp [pow_succ', mul_assoc]
  constructor
  · rintro ⟨h1 | ⟨u, rfl⟩, h1'⟩
    · exact absurd h1 h1'
    · obtain ⟨k, M, hu⟩ := (exists_eq_mul_of_one_iff _).1 ⟨u, rfl⟩
      exact ⟨k, M, by rw [h, ← hu, mul_assoc]⟩
  · rintro ⟨k, M, rfl⟩
    obtain ⟨u, hu⟩ := (exists_eq_mul_of_one_iff _).2 ⟨k, M, rfl⟩
    rw [h, hu, ← mul_assoc]
    exact ⟨Or.inr ⟨u, rfl⟩, fun h1 => by simpa using congrArg FreeMonoid.length h1⟩

/-- The non-empty convergent words correspond one to one to the exponents at which the series of a
multiple zeta value converges: positive exponents of which the last is at least two. -/
theorem bijOn_zetaIndex :
    Set.BijOn zetaIndex {w | IsConvergent w ∧ w ≠ 1} {s | MultipleZeta.IsAdmissible s} := by
  refine Set.InvOn.bijOn (f' := fun s => ((s.reverse.map (· - 1)).map fun k =>
    FreeMonoid.of (0 : Fin 2) ^ k * FreeMonoid.of 1).prod) ⟨?_, ?_⟩ ?_ ?_
  · intro w hw
    obtain ⟨k, M, rfl⟩ := (isConvergent_and_ne_one_iff w).1 hw
    change (List.map _ ((zetaIndex _).reverse.map _)).prod = _
    rw [zetaIndex_prod, List.reverse_reverse, List.map_map (g := (· - 1))]
    exact congrArg (fun M => (List.map _ M).prod) ((List.map_congr_left fun _ _ => rfl).trans
      (List.map_id _))
  · rintro s ⟨-, hs, -⟩
    change zetaIndex (List.map _ _).prod = _
    rw [zetaIndex_prod, List.map_map, ← List.map_reverse, List.reverse_reverse]
    exact (List.map_congr_left fun n hn => Nat.sub_add_cancel (hs n hn)).trans (List.map_id s)
  · intro w hw
    obtain ⟨k, M, rfl⟩ := (isConvergent_and_ne_one_iff w).1 hw
    change MultipleZeta.IsAdmissible (zetaIndex _)
    rw [zetaIndex_prod]
    refine ⟨by simp, fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      exact Nat.succ_pos b
    · have : a = k + 1 + 1 := by simpa [eq_comm] using ha
      omega
  · rintro s ⟨h0, hs, hl⟩
    refine (isConvergent_and_ne_one_iff _).2 ?_
    obtain ⟨t, n, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left (by rintro rfl; simp at h0)
    have hn : 2 ≤ n := hl n (by simp)
    have hn' : n - 1 = n - 2 + 1 := by omega
    exact ⟨n - 2, t.reverse.map (· - 1), by simp [← hn']⟩

/-- The exponents of a convergent word add up to the number of its letters. -/
theorem weight_zetaIndex {w : FreeMonoid (Fin 2)} (hw : IsConvergent w) :
    MultipleZeta.weight (zetaIndex w) = w.length := by
  by_cases h1 : w = 1
  · rw [h1]
    rfl
  obtain ⟨k, M, rfl⟩ := (isConvergent_and_ne_one_iff w).1 ⟨hw, h1⟩
  rw [zetaIndex_prod, MultipleZeta.weight, List.sum_reverse, FreeMonoid.length,
    FreeMonoid.toList_prod, List.length_flatten, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, FreeMonoid.toList_mul, toList_of_pow,
    FreeMonoid.toList_of, List.length_append, List.length_replicate, List.length_singleton]

/-- The multiple zeta value of the word `A ^ p₁ B ^ q₁ ⋯ A ^ pₗ B ^ qₗ` is the one that the library
gives to the two multi-indices. -/
theorem multipleZeta_zetaIndex_eq_etaRev {l : ℕ} {p q : Fin l → ℕ} (hp : ∀ i, p i ≠ 0)
    (hq : ∀ i, q i ≠ 0) :
    multipleZeta (zetaIndex
      (List.ofFn fun i => FreeMonoid.of 0 ^ p i * FreeMonoid.of 1 ^ q i).prod) =
        MultipleZeta.etaRev p q := by
  have h := zetaIndex_blocks (List.ofFn fun i => (p i, q i)) fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Nat.pos_of_ne_zero (hq i)
  rw [List.map_ofFn, List.map_ofFn] at h
  rw [← Checks.KZCoefficients.multipleZeta_eq_etaRev hp hq]
  exact congrArg multipleZeta h

end Exponents

section Regularisation

/-- Linear maps on the polynomials in `α` and `β` over the free algebra agree when they agree on
the monomials. -/
theorem linearMap_ext {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {f g : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] E}
    (h : ∀ m s, f (m ⊗ₜ MvPolynomial.monomial s 1) = g (m ⊗ₜ MvPolynomial.monomial s 1)) : f = g :=
  TensorProduct.ext <| LinearMap.ext fun m => (MvPolynomial.basisMonomials _ _).ext fun s => by
    have e := congrFun (MvPolynomial.coe_basisMonomials (Fin 2) ℂ) s
    rw [e]
    exact h m s

/-- A letter `B` in front is killed: `B` minus `β` becomes zero. -/
theorem collect_substitute_one_mul (x : FreeAlgebra ℂ (Fin 2)) :
    collect (substitute (ι ℂ 1 * x)) = 0 := by
  have h : collect ∘ₗ LinearMap.mulLeft ℂ (substitute (ι ℂ 1)) = 0 := linearMap_ext fun m s => by
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, substitute, lift_ι_apply, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, map_sub, collect_tmul_monomial,
      collect_tmul_monomial]
    simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq,
      not_false_eq_true, Finsupp.single_eq_of_ne, zero_ne_one, zero_add, LinearMap.zero_apply]
    rw [mul_assoc, ← mul_assoc (ι ℂ 1 ^ s 1), ← pow_succ, add_comm 1, sub_self]
  rw [map_mul]
  exact LinearMap.congr_fun h _

/-- A letter `A` behind is killed. -/
theorem collect_substitute_mul_zero (x : FreeAlgebra ℂ (Fin 2)) :
    collect (substitute (x * ι ℂ 0)) = 0 := by
  have h : collect ∘ₗ LinearMap.mulRight ℂ (substitute (ι ℂ 0)) = 0 := linearMap_ext fun m s => by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, substitute, lift_ι_apply, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
      MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, map_sub, collect_tmul_monomial,
      collect_tmul_monomial]
    simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq,
      one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, LinearMap.zero_apply]
    rw [mul_assoc m, ← pow_succ', sub_self]
  rw [map_mul]
  exact LinearMap.congr_fun h _

/-- The terms of the regularisation of a series. -/
theorem component_regularise (d : ℕ) (x : GradedCompletion (gradedPart ℂ (Fin 2))) :
    GradedCompletion.component (gradedPart ℂ (Fin 2)) d (regularise x) =
      collect (substitute (GradedCompletion.component (gradedPart ℂ (Fin 2)) d x)) :=
  GradedCompletion.component_mapL _ _ d x

/-- **The regularisation leaves the associator as it is.** -/
theorem regularise_phi : regularise KZ.phi = KZ.phi := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_regularise, KZAssociator.phi_eq_kzPhi]
  set φ := GradedCompletion.component (gradedPart ℂ (Fin 2)) d
    (KZAssociator.kzPhi (KZAssociator.letter 0) (KZAssociator.letter 1)) with hφ
  let a : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ := ι ℂ 0 ⊗ₜ 1
  let b : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ := ι ℂ 1 ⊗ₜ 1
  let g : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ := 1 ⊗ₜ (-MvPolynomial.X 0)
  let h : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ := 1 ⊗ₜ (-MvPolynomial.X 1)
  have key := Checks.KZCoefficients.lift_kzPhi_add a b g h (by simp [a, g]) (by simp [b, g])
    (by simp [a, h]) (by simp [b, h]) (by simp [g, h, mul_comm]) d
  have h1 : substitute = lift ℂ ![a + g, b + h] := FreeAlgebra.hom_ext <| funext fun i => by
    fin_cases i <;> simp [substitute, a, b, g, h, tmul_neg, sub_eq_add_neg]
  have h2 : lift ℂ ![a, b] = Algebra.TensorProduct.includeLeft := FreeAlgebra.hom_ext <|
    funext fun i => by fin_cases i <;> simp [a, b]
  rw [h1, key, h2, Algebra.TensorProduct.includeLeft_apply]
  have h3 : ∀ x, collect (x ⊗ₜ 1) = x := fun x => by simpa using collect_tmul_monomial x 0
  exact h3 φ

/-- A word of `d` letters, as a series, is its own term of degree `d`. -/
theorem component_word (w : FreeMonoid (Fin 2)) (d : ℕ) :
    GradedCompletion.component (gradedPart ℂ (Fin 2)) d (FreeMonoid.lift KZ.gen w) =
      if d = w.length then basisFreeMonoid ℂ (Fin 2) w else 0 := by
  induction w using FreeMonoid.inductionOn' generalizing d with
  | one =>
    rw [map_one, GradedCompletion.component_one, FreeMonoid.length_one, basisFreeMonoid_apply,
      map_one]
  | of_mul i w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, KZ.gen]
    rcases d with _ | d
    · rw [GradedCompletion.component_zero_mul, GradedCompletion.component_ofHomogeneous,
        if_neg (by decide), zero_mul, if_neg]
      rw [FreeMonoid.length_mul, FreeMonoid.length_of]
      omega
    · have hi : basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of i) = ι ℂ i := by
        rw [basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
      rw [KZAssociator.component_ofHomogeneous_one_mul, ih, FreeMonoid.length_mul,
        FreeMonoid.length_of, ← basisFreeMonoid_mul, hi, mul_ite, mul_zero]
      exact if_congr (by omega) rfl rfl

/-- **The regularisation sends the divergent words to zero.** -/
theorem regularise_word_of_not_isConvergent {w : FreeMonoid (Fin 2)} (hw : ¬IsConvergent w) :
    regularise (FreeMonoid.lift KZ.gen w) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_regularise, component_word, map_zero]
  split_ifs
  · rcases (not_isConvergent_iff w).1 hw with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [← basisFreeMonoid_mul, basisFreeMonoid_apply _ _ (FreeMonoid.of 1),
        FreeMonoid.lift_eval_of, collect_substitute_one_mul]
    · rw [← basisFreeMonoid_mul, basisFreeMonoid_apply _ _ (FreeMonoid.of 0),
        FreeMonoid.lift_eval_of, collect_substitute_mul_zero]
  · rw [map_zero, map_zero]

/-- **The regularisation is idempotent.** -/
theorem regularise_regularise (x : GradedCompletion (gradedPart ℂ (Fin 2))) :
    regularise (regularise x) = regularise x := by
  let ev : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FreeAlgebra ℂ (Fin 2) :=
    (Algebra.TensorProduct.rid ℂ ℂ (FreeAlgebra ℂ (Fin 2))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) (MvPolynomial.aeval fun _ => 0))
  have h1 : ev.comp substitute = AlgHom.id ℂ _ := FreeAlgebra.hom_ext <| funext fun i => by
    simp [ev, substitute]
  have h2 : (collect ∘ₗ substitute.toLinearMap) ∘ₗ collect =
      (collect ∘ₗ substitute.toLinearMap) ∘ₗ ev.toLinearMap := linearMap_ext fun m s => by
    change collect (substitute (collect _)) = collect (substitute (ev _))
    rw [collect_tmul_monomial]
    by_cases h0 : s 0 = 0
    · by_cases h1 : s 1 = 0
      · have hs : s = 0 := Finsupp.ext fun i => by fin_cases i <;> assumption
        simp [hs, ev]
      · have e : ev (m ⊗ₜ MvPolynomial.monomial s 1) = 0 := by
          simp [ev, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, h1]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [e, hk, pow_succ', mul_assoc, collect_substitute_one_mul, map_zero substitute, map_zero]
    · have e : ev (m ⊗ₜ MvPolynomial.monomial s 1) = 0 := by
        simp [ev, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, h0]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [e, hk, pow_succ, ← mul_assoc m, ← mul_assoc, collect_substitute_mul_zero,
        map_zero substitute, map_zero]
  refine GradedCompletion.ext fun d => ?_
  rw [component_regularise, component_regularise]
  refine (LinearMap.congr_fun h2 _).trans ?_
  change collect (substitute (ev.comp substitute _)) = _
  rw [h1]
  rfl

end Regularisation

section Twin

open Polynomial

/-- The substitution and the collection of variables, with polynomials in one variable whose
coefficients are polynomials in the other. -/
theorem collect_substitute_eq_sandwich (x : FreeAlgebra ℂ (Fin 2)) :
    collect (substitute x) = NoncommPowerSeries.sandwich (lift ℂ ![C (C (ι ℂ 0)) - X,
      C (C (ι ℂ 1) - X)] x) := by
  let T : FreeAlgebra ℂ (Fin 2) ⊗[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (FreeAlgebra ℂ (Fin 2))[X][X] :=
    TensorProduct.lift <| LinearMap.flip <| (MvPolynomial.basisMonomials (Fin 2) ℂ).constr ℂ
      fun s => (monomial (s 0)).restrictScalars ℂ ∘ₗ (monomial (s 1)).restrictScalars ℂ
  have hT : ∀ m s, T (m ⊗ₜ MvPolynomial.monomial s 1) = monomial (s 0) (monomial (s 1) m) := by
    intro m s
    have h := congrFun (MvPolynomial.coe_basisMonomials (Fin 2) ℂ) s
    change TensorProduct.lift _ _ = _
    rw [TensorProduct.lift.tmul, LinearMap.flip_apply, ← h, Module.Basis.constr_basis]
    rfl
  have hc : collect = NoncommPowerSeries.sandwich ∘ₗ T := linearMap_ext fun m s => by
    rw [LinearMap.comp_apply, hT, collect_tmul_monomial]
    simp [NoncommPowerSeries.sandwich, sum_monomial_index, mul_assoc]
  let S : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] (FreeAlgebra ℂ (Fin 2))[X][X] :=
    lift ℂ ![C (C (ι ℂ 0)) - X, C (C (ι ℂ 1) - X)]
  have key : ∀ x z, T (substitute x * z) = S x * T z := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro z
      rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul, ← Algebra.smul_def]
    | grade1 i =>
      have e : T ∘ₗ LinearMap.mulLeft ℂ (substitute (ι ℂ i)) =
          LinearMap.mulLeft ℂ (S (ι ℂ i)) ∘ₗ T := linearMap_ext fun m s => by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, substitute, lift_ι_apply, sub_mul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          one_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, map_sub, hT, hT,
          LinearMap.comp_apply, LinearMap.mulLeft_apply, hT, lift_ι_apply]
        fin_cases i
        · have h := sub_mul (C (C (ι ℂ (0 : Fin 2)))) X (monomial (s 0) (monomial (s 1) m))
          refine Eq.trans ?_ h.symm
          simp [C_mul_monomial, X_mul_monomial, add_comm]
        · have h := sub_mul (C (ι ℂ (1 : Fin 2))) X (monomial (s 1) m)
          refine Eq.trans ?_ C_mul_monomial.symm
          refine Eq.trans ?_ (congrArg (monomial (s 0)) h.symm)
          simp [C_mul_monomial, X_mul_monomial, add_comm]
      exact LinearMap.congr_fun e
    | mul x y hx hy =>
      intro z
      rw [map_mul substitute, mul_assoc, hx, hy, map_mul S, mul_assoc]
    | add x y hx hy =>
      intro z
      rw [map_add, add_mul, map_add, hx, hy, map_add S, add_mul]
  have h1 : T 1 = 1 := by
    rw [Algebra.TensorProduct.one_def]
    simpa using hT 1 0
  have h := key x 1
  rw [mul_one, h1, mul_one] at h
  rw [hc, LinearMap.comp_apply, h]

/-- The regularisation is the one that the library has on power series over the free algebra. -/
theorem coe_regularise (x : GradedCompletion (gradedPart ℂ (Fin 2))) :
    (regularise x : PowerSeries (FreeAlgebra ℂ (Fin 2))) =
      NoncommPowerSeries.regularization (x : PowerSeries (FreeAlgebra ℂ (Fin 2))) := by
  refine PowerSeries.ext fun d => ?_
  rw [Checks.KZCoefficients.coeff_regularization, Checks.KZCoefficients.regularise_eq_sandwich,
    ← collect_substitute_eq_sandwich]
  exact component_regularise d x

/-- **The regularisation of a product of blocks**: the letters `A` and `B` that are taken out of the
blocks `A ^ pᵢ B ^ qᵢ` go to the two ends, with signs and binomial coefficients. -/
theorem collect_substitute_blocks {l : ℕ} (p q : Fin l → ℕ) :
    collect (substitute (List.ofFn fun i => ι ℂ 0 ^ p i * ι ℂ 1 ^ q i).prod) =
      ∑ r ∈ Fintype.piFinset fun i => Finset.range (p i + 1),
        ∑ s ∈ Fintype.piFinset fun i => Finset.range (q i + 1),
          ((∏ i, ((-1) ^ r i * ((p i).choose (r i) : ℂ))) *
            ∏ i, ((-1) ^ s i * ((q i).choose (s i) : ℂ))) •
            (ι ℂ 1 ^ (∑ i, s i) *
              (List.ofFn fun i => ι ℂ 0 ^ (p i - r i) * ι ℂ 1 ^ (q i - s i)).prod *
                ι ℂ 0 ^ ∑ i, r i) := by
  rw [collect_substitute_eq_sandwich, ← Checks.KZCoefficients.regularise_eq_sandwich]
  exact Checks.KZCoefficients.regularise_blockProd p q

end Twin

section Coefficients

open Classical in
/-- The coefficients of a word. -/
theorem wordCoeff_word (v w : FreeMonoid (Fin 2)) :
    KZ.wordCoeff v (FreeMonoid.lift KZ.gen w) = if v = w then 1 else 0 := by
  rw [KZ.wordCoeff, component_word]
  by_cases h : v = w
  · rw [if_pos (congrArg FreeMonoid.length h), if_pos h, Module.Basis.repr_self, h,
      Finsupp.single_eq_same]
  · rw [if_neg h]
    split_ifs
    · rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm h)]
    · rw [map_zero, Finsupp.zero_apply]

/-- A term of a series is the sum of its words. -/
theorem component_eq_sum (n : ℕ) (x : GradedCompletion (gradedPart ℂ (Fin 2))) :
    GradedCompletion.component (gradedPart ℂ (Fin 2)) n x = ∑ u : Fin n → Fin 2,
      KZ.wordCoeff (FreeMonoid.ofList (List.ofFn u)) x •
        basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList (List.ofFn u)) := by
  classical
  have hinj : Function.Injective fun u : Fin n → Fin 2 => FreeMonoid.ofList (List.ofFn u) :=
    FreeMonoid.ofList.injective.comp List.ofFn_injective
  rw [Checks.KZCoefficients.eq_sum_repr (GradedCompletion.component_mem n x)]
  have himage : (KZAssociator.finite_words (Fin 2) n).toFinset =
      Finset.univ.image fun u : Fin n → Fin 2 => FreeMonoid.ofList (List.ofFn u) := by
    ext w
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro rfl
      exact ⟨w.toList.get, Finset.mem_univ _, List.ofFn_get w.toList⟩
    · rintro ⟨u, -, rfl⟩
      exact List.length_ofFn
  rw [himage, Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [KZ.wordCoeff, FreeMonoid.length, FreeMonoid.toList_ofList, List.length_ofFn]

/-- The coefficients of the regularisation of a series. -/
theorem wordCoeff_regularise (w : FreeMonoid (Fin 2)) (x : GradedCompletion (gradedPart ℂ (Fin 2)))
    {n : ℕ} (hn : w.length = n) : KZ.wordCoeff w (regularise x) = ∑ u : Fin n → Fin 2,
      KZ.wordCoeff (FreeMonoid.ofList (List.ofFn u)) x *
        regularisedCoeff (FreeMonoid.ofList (List.ofFn u)) w := by
  subst hn
  rw [KZ.wordCoeff, component_regularise, component_eq_sum, map_sum, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : regularisedCoeff (FreeMonoid.ofList (List.ofFn u)) w = (basisFreeMonoid ℂ (Fin 2)).repr
      (collect (substitute (basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList (List.ofFn u))))) w := by
    rw [regularisedCoeff, KZ.wordCoeff, component_regularise, component_word, if_pos]
    exact List.length_ofFn.symm
  rw [hu, map_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coefficient of a convergent word in the associator is up to sign a multiple zeta value. -/
theorem wordCoeff_phi_of_isConvergent {w : FreeMonoid (Fin 2)} (hw : IsConvergent w) :
    KZ.wordCoeff w KZ.phi = (-1) ^ w.toList.count 1 * multipleZeta (zetaIndex w) := by
  obtain ⟨L, hL, hw'⟩ : ∃ L : List (ℕ × ℕ), (∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) ∧
      Checks.KZCoefficients.blockWord L = w.toList := by
    rcases (isConvergent_iff w).1 hw with rfl | ⟨h0, h1⟩
    · exact ⟨[], by simp, rfl⟩
    · exact Checks.KZCoefficients.exists_blockWord_eq h0 h1
  have hprod : (L.map fun x =>
      FreeMonoid.of (0 : Fin 2) ^ x.1 * FreeMonoid.of 1 ^ x.2).prod = w := by
    refine FreeMonoid.toList.injective ?_
    rw [FreeMonoid.toList_prod, ← hw', Checks.KZCoefficients.blockWord, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply, FreeMonoid.toList_mul, toList_of_pow, toList_of_pow]
  have h := Checks.KZCoefficients.repr_kzPhi_blockWord hL
  rw [hw'] at h
  rw [KZ.wordCoeff, KZAssociator.phi_eq_kzPhi, ← hprod, zetaIndex_blocks L fun x hx => (hL x hx).2,
    hprod, ← hw', Checks.KZCoefficients.count_blockWord]
  exact h

/-- **The formula of Le and Murakami**: `coeff w` is the coefficient of the word `w` in the
Knizhnik–Zamolodchikov associator. -/
theorem coeff_eq_wordCoeff_phi (w : FreeMonoid (Fin 2)) : coeff w = KZ.wordCoeff w KZ.phi := by
  classical
  conv_rhs => rw [← regularise_phi, wordCoeff_regularise w _ rfl]
  rw [coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rw [wordCoeff_phi_of_isConvergent h]
    rfl
  · rw [regularisedCoeff, regularise_word_of_not_isConvergent h, KZ.wordCoeff_zero, mul_zero]

/-- **The regularisation takes `A B` to `A B - B A`.** -/
theorem regularise_zero_one :
    regularise (KZ.gen 0 * KZ.gen 1) = KZ.gen 0 * KZ.gen 1 - KZ.gen 1 * KZ.gen 0 := by
  have hw : ∀ i j : Fin 2, KZ.gen i * KZ.gen j =
      FreeMonoid.lift KZ.gen (FreeMonoid.of i * FreeMonoid.of j) := fun i j => by
    rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have hb : ∀ i j : Fin 2, basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of i * FreeMonoid.of j) =
      ι ℂ i * ι ℂ j := fun i j => by
    rw [basisFreeMonoid_apply, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have h : collect (substitute (ι ℂ 0 * ι ℂ 1)) = ι ℂ 0 * ι ℂ 1 - ι ℂ 1 * ι ℂ 0 := by
    have h0 : ∀ x, collect (x ⊗ₜ 1) = x := fun x => by simpa using collect_tmul_monomial x 0
    have h1 : ∀ x i, collect (x ⊗ₜ MvPolynomial.X i) = if i = 0 then x * ι ℂ 0 else ι ℂ 1 * x :=
      fun x i => by
        rw [MvPolynomial.X, collect_tmul_monomial]
        fin_cases i <;> simp
    have h2 : collect (1 ⊗ₜ (MvPolynomial.X 0 * MvPolynomial.X 1)) = ι ℂ 1 * ι ℂ 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        collect_tmul_monomial]
      simp
    rw [map_mul, substitute, lift_ι_apply, lift_ι_apply, sub_mul, mul_sub, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      one_mul, one_mul, mul_one, mul_one, map_sub, map_sub, map_sub, h0, h1, h1, h2]
    simp
  refine GradedCompletion.ext fun d => ?_
  rw [component_regularise, map_sub, hw, hw, component_word, component_word, hb, hb]
  simp only [FreeMonoid.length_mul, FreeMonoid.length_of]
  split_ifs
  · exact h
  · rw [map_zero, map_zero, sub_zero]

/-- The associator begins with `1`. -/
theorem coeff_one : coeff 1 = 1 := by
  have h : (1 : FreeAlgebra ℂ (Fin 2)) = basisFreeMonoid ℂ (Fin 2) 1 := by
    rw [basisFreeMonoid_apply, map_one]
  rw [coeff_eq_wordCoeff_phi, KZAssociator.phi_eq_kzPhi, KZ.wordCoeff, FreeMonoid.length_one,
    KZAssociator.component_zero_kzPhi, h, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The associator has no terms of degree one. -/
theorem coeff_of (i : Fin 2) : coeff (FreeMonoid.of i) = 0 := by
  classical
  rw [coeff, Finset.sum_filter]
  refine Finset.sum_eq_zero fun u _ => if_neg fun h => ?_
  have hl : (FreeMonoid.ofList (List.ofFn u)).length = 1 := List.length_ofFn
  rcases h with h | ⟨v, h⟩
  · rw [h, FreeMonoid.length_one] at hl
    exact absurd hl zero_ne_one
  · rw [h, FreeMonoid.length_mul, FreeMonoid.length_mul, FreeMonoid.length_of,
      FreeMonoid.length_of] at hl
    omega

/-- The coefficient of `A B` in the associator is `-ζ(2)`. -/
theorem coeff_zero_one : coeff (FreeMonoid.of 0 * FreeMonoid.of 1) = -(multipleZeta [2] : ℂ) := by
  rw [coeff_eq_wordCoeff_phi, wordCoeff_phi_of_isConvergent isConvergent_zero_one]
  have h := zetaIndex_pow_mul 1
  rw [pow_one] at h
  rw [h]
  simp

/-- The regularisation of the word `A B` has the coefficient `-1` at the word `B A`. -/
theorem regularisedCoeff_zero_one : regularisedCoeff (FreeMonoid.of 0 * FreeMonoid.of 1)
    (FreeMonoid.of 1 * FreeMonoid.of 0) = -1 := by
  have hw : ∀ i j : Fin 2, KZ.gen i * KZ.gen j =
      FreeMonoid.lift KZ.gen (FreeMonoid.of i * FreeMonoid.of j) := fun i j => by
    rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have hsub : ∀ v x y, KZ.wordCoeff v (x - y) = KZ.wordCoeff v x - KZ.wordCoeff v y := by
    intro v x y
    simp only [KZ.wordCoeff, map_sub, Finsupp.sub_apply]
  rw [regularisedCoeff, ← hw, regularise_zero_one, hsub, hw, hw, wordCoeff_word, wordCoeff_word,
    if_neg, if_pos rfl, zero_sub]
  exact fun h => absurd (congrArg (fun w => w.toList.head?) h) (by simp)

/-- The coefficient of `B A` in the associator is `ζ(2)`. -/
theorem coeff_one_zero : coeff (FreeMonoid.of 1 * FreeMonoid.of 0) = multipleZeta [2] := by
  have h1 := wordCoeff_regularise (FreeMonoid.of 1 * FreeMonoid.of 0) KZ.phi (n := 2) rfl
  rw [regularise_phi, ← coeff_eq_wordCoeff_phi] at h1
  rw [h1, Finset.sum_eq_single ![0, 1]]
  · have h2 : FreeMonoid.ofList (List.ofFn ![(0 : Fin 2), 1]) = FreeMonoid.of 0 * FreeMonoid.of 1 :=
      rfl
    have h3 := coeff_zero_one
    rw [coeff_eq_wordCoeff_phi] at h3
    rw [h2, regularisedCoeff_zero_one, h3, neg_mul_neg, mul_one]
  · intro u _ hu
    have h2 : ¬IsConvergent (FreeMonoid.ofList (List.ofFn u)) := by
      rw [isConvergent_iff]
      rintro (h | ⟨h, h'⟩)
      · exact absurd (congrArg FreeMonoid.length h) (by simp [FreeMonoid.length])
      · refine hu (funext fun i => ?_)
        fin_cases i
        · simpa using h
        · simpa [List.ofFn_succ] using h'
    rw [regularisedCoeff, regularise_word_of_not_isConvergent h2, KZ.wordCoeff_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Coefficients

end Published2.KZAssociator.Sanity
