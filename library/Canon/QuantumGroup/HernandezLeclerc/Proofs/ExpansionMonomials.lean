/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.QuantumGroup.HernandezLeclerc.Proofs.ExpansionLeading

/-!
# The cluster monomials of the bipartite seed with a frozen copy of the vertices

Let numbers `g γ β` obey the rule of reflections.  Then the cluster monomials of the seed of
Hernandez and Leclerc are exactly the products of a monomial `∏ f i ^ e i` in the frozen members
and the expansion of a `γ` with `γ i ≤ e i` for all `i`: such a product is a cluster monomial by
the least exponent of each frozen member, and every cluster monomial is one as it is determined by
its leading exponent.

## Main statements

* `Cluster.IsExpansionRule.apply_corner`: the numbers at the corners are one.
* `Cluster.clusterMonomials_hernandezLeclercMatrix`.
-/

noncomputable section

namespace Cluster

open Finset SkewSymmetrizableSeed

section General

variable {m : ℕ} {ex : Finset (Fin m)}

open MvPolynomial in
/-- **The numbers at the corners are one**: on a set `T` without edges `g γ β = 1` for `β` the
positive part of `γ` on `T`. -/
theorem IsExpansionRule.apply_corner {a : ex → ex → ℕ} {g : (ex → ℤ) → (ex → ℕ) → ℕ}
    (hg : IsExpansionRule a g) (T : Finset ex) (hT : ∀ k ∈ T, ∀ l ∈ T, a k l = 0) (γ : ex → ℤ) :
    g γ (fun k => if k ∈ T then (γ k).toNat else 0) = 1 := by
  set T' := T.filter fun k => 0 < γ k with hT'
  set c : ex → ℕ := fun k => if k ∈ T' then (γ k).toNat else 0 with hc
  have hcT : (fun k => if k ∈ T then (γ k).toNat else 0) = c := funext fun k => by
    by_cases hk : k ∈ T <;> by_cases hpos : 0 < γ k <;> simp [hc, hT', hk, hpos]
    omega
  rw [hcT]
  let γ' : ex → ℤ := fun k => if k ∈ T' then -γ k else γ k
  have hzero : (0 : ex → ℕ) ∈ expansionBox ∅ γ := zero_mem_expansionBox _ _
  have h := congrArg (aeval fun _ : ex => (Polynomial.X : Polynomial ℕ))
    (hg.move T' ∅ γ γ' (disjoint_empty_right _)
      (fun k hk l hl => hT k (mem_filter.1 hk).1 l (mem_filter.1 hl).1) (by simp)
      (fun k hk => (mem_filter.1 (by simpa using hk : k ∈ T')).2)
      (fun j hj => by simp [γ', hj]) (fun j hj => by simp [γ', hj]) 0 hzero)
  have hbox : expansionBox T' γ' = {0} := by
    refine eq_singleton_iff_unique_mem.2 ⟨zero_mem_expansionBox _ _, fun ν hν => funext fun k => ?_⟩
    have h1 := mem_expansionBox.1 hν k
    by_cases hk : k ∈ T'
    · have := (mem_filter.1 hk).2
      simp only [hk, if_true, γ'] at h1
      simp only [Pi.zero_apply]
      omega
    · simpa [hk] using h1
  simp only [hbox, sum_singleton, map_mul, map_sum, map_prod, map_pow, map_add, map_one,
    map_natCast, aeval_X, sum_empty, pow_zero, prod_const_one, one_mul, zero_add, Pi.zero_apply,
    notMem_empty, if_false, mul_one, prod_pow_eq_pow_sum,
    show (fun _ : ex => (0 : ℕ)) = 0 from rfl, hg.zero, Nat.cast_one] at h
  have h' := congrArg (fun p : Polynomial ℕ => p.coeff (∑ j ∈ T', (γ j).toNat)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_one_add_X_pow, Nat.choose_self, Nat.cast_id, mul_ite, mul_one, mul_zero] at h'
  rw [sum_eq_single c] at h'
  · rwa [if_pos (sum_congr rfl fun j hj => by simp [hc, hj])] at h'
  · intro ν hν hne
    refine if_neg fun he => hne (funext fun k => ?_)
    have hle : ∀ j ∈ T', ν j ≤ (γ j).toNat := fun j hj => by
      simpa [hj] using mem_expansionBox.1 hν j
    have h1 := mem_expansionBox.1 hν k
    by_cases hk : k ∈ T'
    · simp only [hc, hk, if_true]
      exact (Finset.sum_eq_sum_iff_of_le hle).1 he.symm k hk
    · simpa [hc, hk] using h1
  · exact fun hn => absurd (mem_expansionBox.2 fun k => by split_ifs <;> simp_all) hn

/-- A Laurent monomial moves the leading exponent. -/
theorem HasLeadingExponent.prod_zpow_mul {B : Matrix (Fin m) ex ℤ}
    {z : FractionRing (MvPolynomial (Fin m) ℚ)} {g : Fin m → ℤ} (h : HasLeadingExponent B z g)
    (e : Fin m → ℤ) :
    HasLeadingExponent B ((∏ i, algebraMap (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ)) (MvPolynomial.X i) ^ e i) * z) (e + g) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun ν _ => ?_
  rw [mul_left_comm, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [← zpow_add₀ (isPositiveFamily_X.ne_zero i), add_assoc, Pi.add_apply (f := e)]

end General

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {I₀ : Finset (Fin n)}

/-- Two labels of a sign are not joined. -/
theorem bipartiteAdjacency_eq_zero (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {l k : mutableLabels n} (h : mutableVertex l ∈ I₀ ↔ mutableVertex k ∈ I₀) :
    bipartiteAdjacency A l k = 0 :=
  if_neg fun hlt => by
    have := hI₀ _ _ hlt
    tauto

/-- The seed of Hernandez and Leclerc is a bipartite block. -/
theorem isBipartiteBlock_hernandezLeclercMatrix (hsym : ∀ i j, A i j = A j i)
    (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    IsBipartiteBlock (bipartiteAdjacency A) univ (bipartiteSign I₀)
      (-hernandezLeclercMatrix A I₀) := by
  refine ⟨fun k _ => ?_, fun k _ l _ => ?_, fun k _ l _ => ?_, fun k _ l _ h => ?_⟩
  · unfold bipartiteSign
    split_ifs <;> simp
  · obtain ⟨j, rfl⟩ := (mutableEquiv n).surjective l
    rw [coe_mutableEquiv, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
      Fin.addCases_left,
      bipartiteAdjacency, bipartiteSign, mutableVertex_mutableEquiv]
    by_cases hjk : A j (mutableVertex k) < 0
    · have := hI₀ _ _ hjk
      by_cases hj : j ∈ I₀ <;> simp_all
    · simp [hjk]
  · rw [bipartiteAdjacency, bipartiteAdjacency, hsym]
  · unfold bipartiteSign
    by_cases hlk : mutableVertex l ∈ I₀ ↔ mutableVertex k ∈ I₀
    · exact absurd (bipartiteAdjacency_eq_zero hI₀ hlk) h
    · split_ifs <;> simp_all

/-- The signed entry in the row of a frozen label. -/
theorem bipartiteSign_mul_natAdd (s : Fin n) (k : mutableLabels n) :
    bipartiteSign I₀ k * (-hernandezLeclercMatrix A I₀) (Fin.natAdd n s) k =
      if mutableVertex k = s then -1 else 0 := by
  simp only [bipartiteSign, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
    Fin.addCases_right]
  by_cases h : s = mutableVertex k
  · subst h
    by_cases hs : mutableVertex k ∈ I₀ <;> simp [hs]
  · simp [h, Ne.symm h]

/-- The frozen rows make the matrix injective. -/
theorem injective_mulVec_hernandezLeclercMatrix :
    Function.Injective ((-hernandezLeclercMatrix A I₀)).mulVec := by
  intro v w h
  funext k
  have h1 := congrFun h (Fin.natAdd n (mutableVertex k))
  simp only [Matrix.mulVec, dotProduct, hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply,
    Fin.addCases_right] at h1
  rw [sum_eq_single k, sum_eq_single k] at h1
  · by_cases hk : mutableVertex k ∈ I₀ <;> simpa [hk] using h1
  all_goals first
    | exact fun hn => absurd (mem_univ k) hn
    | exact fun l _ hl => by
        rw [if_neg fun e : mutableVertex k = mutableVertex l =>
          hl ((mutableEquiv n).symm.injective e).symm, neg_zero, zero_mul]

variable {g : (mutableLabels n → ℤ) → (mutableLabels n → ℕ) → ℕ}

/-- The least exponent of a frozen member in an expansion. -/
theorem hasTropicalValue_expansion (hg : IsExpansionRule (bipartiteAdjacency A) g)
    (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (γ : mutableLabels n → ℤ) (s : Fin n) :
    HasTropicalValue (Fin.natAdd n s) (blockExpansion g univ γ (bipartiteSign I₀)
      ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀)))
      (-((γ (mutableEquiv n s)).toNat : ℤ)) := by
  have hX : ∀ u : Fin (n + n), HasTropicalValue (Fin.natAdd n s) (indeterminates u)
      (if u = Fin.natAdd n s then 1 else 0) := fun u => hasTropicalValue_X _ u
  have hu : ∀ k, HasTropicalValue (Fin.natAdd n s) (bipartiteVar (bipartiteSign I₀)
      ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀)) k)
      (if mutableVertex k = s then -1 else 0) := fun k => by
    have h := hasTropicalValue_prod_zpow univ
      (fun u => bipartiteSign I₀ k * (-hernandezLeclercMatrix A I₀) u k) fun u _ => hX u
    simpa [bipartiteVar, bipartiteSign_mul_natAdd, -Fin.natAdd_eq_addNat, -Matrix.neg_apply] using h
  have hterm : ∀ β : mutableLabels n → ℕ, g γ β ≠ 0 → HasTropicalValue (Fin.natAdd n s)
      ((g γ β : DoubledField n) * ∏ k, bipartiteVar (bipartiteSign I₀)
        ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀)) k ^ β k)
      (-(β (mutableEquiv n s) : ℤ)) := fun β hβ => by
    have h := (hasTropicalValue_natCast (Fin.natAdd n s) hβ).mul
      (hasTropicalValue_prod_zpow univ (fun k => (β k : ℤ)) fun k _ => hu k)
    rw [zero_add, sum_eq_single (mutableEquiv n s) (fun k _ hk => by
      rw [if_neg fun e => hk (by rw [← e]; exact ((mutableEquiv n).apply_symm_apply k).symm),
        mul_zero]) (by simp), mutableVertex_mutableEquiv, if_pos rfl, mul_neg, mul_one] at h
    simpa using h
  have hP : HasTropicalValue (Fin.natAdd n s)
      (∏ k : mutableLabels n, indeterminates (k : Fin (n + n)) ^ (-γ k)) 0 := by
    have h := hasTropicalValue_prod_zpow univ (fun k => -γ k)
      fun (k : mutableLabels n) _ => hX (k : Fin (n + n))
    rwa [sum_eq_zero fun k _ => by
      rw [← (mutableEquiv n).apply_symm_apply k, coe_mutableEquiv,
        if_neg (natAdd_ne_castAdd s _).symm, mul_zero]] at h
  set c : mutableLabels n → ℕ := fun k =>
    if k ∈ ({mutableEquiv n s} : Finset _) then (γ k).toNat else 0
  have hc : g γ c = 1 := hg.apply_corner _ (fun k hk l hl => by
    rw [mem_singleton.1 hk, mem_singleton.1 hl]
    exact bipartiteAdjacency_eq_zero hI₀ Iff.rfl) γ
  have hsum := hasTropicalValue_sum ((expansionBox univ γ).filter fun β => g γ β ≠ 0)
    (fun β hβ => hterm β (mem_filter.1 hβ).2) (v := -((γ (mutableEquiv n s)).toNat : ℤ))
    (fun β hβ => by
      have := mem_expansionBox.1 (mem_filter.1 hβ).1 (mutableEquiv n s)
      simp only [mem_univ, if_true] at this
      omega)
    (i₀ := c) (mem_filter.2 ⟨mem_expansionBox.2 fun k => by
      simp only [mem_univ, if_true, c]
      split_ifs <;> omega, by rw [hc]; exact one_ne_zero⟩) (by simp [c])
  rw [sum_filter_of_ne fun β _ hβ => (show g γ β ≠ 0 from fun h0 => hβ (by
    rw [h0, Nat.cast_zero, zero_mul]))] at hsum
  simpa [blockExpansion] using hP.mul hsum

/-- **The cluster monomials of the seed of Hernandez and Leclerc** are the products of an
expansion and a monomial in the frozen members with exponents at least the entries of `γ`. -/
theorem clusterMonomials_hernandezLeclercMatrix (hg : IsExpansionRule (bipartiteAdjacency A) g)
    (hsym : ∀ i j, A i j = A j i) (hI₀ : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hdef : IsDefiniteBlock (bipartiteAdjacency A) univ) :
    clusterMonomials ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀)) =
      {z | ∃ (γ : mutableLabels n → ℤ) (f : Fin n → ℕ), (∀ i, γ (mutableEquiv n i) ≤ f i) ∧
        z = (∏ i, indeterminates (Fin.natAdd n i) ^ f i) * blockExpansion g univ γ
          (bipartiteSign I₀) ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀))} := by
  set B := (-hernandezLeclercMatrix A I₀) with hBdef
  set x : Fin (n + n) → DoubledField n := indeterminates
  have hblock := isBipartiteBlock_hernandezLeclercMatrix hsym hI₀
  have hskew : ∀ i j : mutableLabels n, B i j = -B j i := fun i j => by
    obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective i
    obtain ⟨j, rfl⟩ := (mutableEquiv n).surjective j
    exact hernandezLeclercMatrix_skew hsym hI₀ i j
  have hinj : Function.Injective B.mulVec := injective_mulVec_hernandezLeclercMatrix
  have hpos : IsPositiveFamily x := isPositiveFamily_X
  -- a frozen Laurent monomial times an expansion, in a reached cluster
  have hred : ∀ (γ : mutableLabels n → ℤ) (e₀ : Fin n → ℤ), ∃ T, LabelledReachable (x, B) T ∧
      ∃ e : Fin (n + n) → ℤ, (∀ l ∈ mutableLabels n, 0 ≤ e l) ∧
        (∏ i, x (Fin.natAdd n i) ^ e₀ i) * blockExpansion g univ γ (bipartiteSign I₀) (x, B) =
          ∏ l, T.1 l ^ e l ∧
        ∀ i, e (Fin.natAdd n i) = e₀ i - (γ (mutableEquiv n i)).toNat := by
    intro γ e₀
    obtain ⟨T, hT, e, he, heq⟩ := exists_expansion_eq_prod_zpow hg hpos hblock hdef γ
    have hTX : ∀ i, T.1 (Fin.natAdd n i) = x (Fin.natAdd n i) := fun i => by
      clear heq
      induction hT with
      | refl => rfl
      | tail _ hs ih =>
        obtain ⟨k, rfl⟩ := hs
        rw [mutationAt_fst_of_ne _ _ _ (by
          rw [← (mutableEquiv n).apply_symm_apply k, coe_mutableEquiv]
          exact natAdd_ne_castAdd i _), ih]
    have hfroz : ∀ i, e (Fin.natAdd n i) = -((γ (mutableEquiv n i)).toNat : ℤ) := fun i => by
      have hT1 := hasTropicalValue_of_labelledReachable (l := Fin.natAdd n i) (by
          simp [mutableLabels])
        (fun u => hasTropicalValue_X (Fin.natAdd n i) u) hT
      have h1 := hasTropicalValue_prod_zpow univ e fun u _ => hT1 u
      rw [← heq] at h1
      simpa using h1.unique (hasTropicalValue_expansion hg hI₀ γ i)
    refine ⟨T, hT, e + Fin.addCases 0 e₀, fun l hl => ?_, ?_, fun i => by
      rw [Pi.add_apply, Fin.addCases_right, hfroz]
      ring⟩
    · induction l using Fin.addCases with
      | left i => simpa using he _ hl
      | right i => simp [mutableLabels] at hl
    · rw [heq, Fin.prod_univ_add (f := fun l => T.1 l ^ (e + Fin.addCases 0 e₀) l),
        Fin.prod_univ_add (f := fun l => T.1 l ^ e l)]
      simp only [Pi.add_apply, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, add_zero,
        hTX, zpow_add₀ (hpos.ne_zero _), prod_mul_distrib]
      ring
  -- its leading exponent
  have hlead : ∀ (γ : mutableLabels n → ℤ) (e₀ : Fin n → ℤ), HasLeadingExponent B
      ((∏ i, x (Fin.natAdd n i) ^ e₀ i) * blockExpansion g univ γ (bipartiteSign I₀) (x, B))
      (Fin.addCases 0 e₀ + (-Function.extend Subtype.val γ 0 -
        B.mulVec fun k => if bipartiteSign I₀ k = -1 then ((γ k).toNat : ℤ) else 0)) := by
    intro γ e₀
    have hsign : ∀ k, bipartiteSign I₀ k = -1 ↔ k ∈ univ.filter fun k => mutableVertex k ∈ I₀ :=
      fun k => by simp [bipartiteSign]
    have h := (hasLeadingExponent_blockExpansion (B := B) (coeff := g)
      (ε := bipartiteSign I₀) (fun k => hblock.sign k (mem_univ k)) γ (by
        simp only [hsign]
        exact hg.apply_corner _ (fun k hk l hl => bipartiteAdjacency_eq_zero hI₀
          (iff_of_true (mem_filter.1 hk).2 (mem_filter.1 hl).2)) γ)).prod_zpow_mul
      (Fin.addCases 0 e₀)
    rw [Fin.prod_univ_add] at h
    simp only [Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zpow_zero, prod_const_one,
      one_mul] at h
    exact h
  ext z
  constructor
  · rintro ⟨T, hT, a, rfl⟩
    obtain ⟨g₀, hg₀⟩ := exists_hasLeadingExponent hskew hinj hT (a := fun u => (a u : ℤ))
      fun _ _ => Int.natCast_nonneg _
    -- solve for `γ` and the frozen exponents
    let p : Fin n → ℤ := fun i => -g₀ (Fin.castAdd n i)
    let N : Fin n → ℤ := fun i =>
      ∑ l with A (mutableVertex l) i < 0, max (p (mutableVertex l)) 0
    let γ : mutableLabels n → ℤ := fun k => if mutableVertex k ∈ I₀ then p (mutableVertex k)
      else p (mutableVertex k) + N (mutableVertex k)
    let v : mutableLabels n → ℤ := fun k =>
      if bipartiteSign I₀ k = -1 then ((γ k).toNat : ℤ) else 0
    let e₀ : Fin n → ℤ := fun i => g₀ (Fin.natAdd n i) + B.mulVec v (Fin.natAdd n i)
    have hv : ∀ k, v k = if mutableVertex k ∈ I₀ then max (p (mutableVertex k)) 0 else 0 :=
      fun k => by
        by_cases hk : mutableVertex k ∈ I₀ <;> simp [v, γ, bipartiteSign, hk]
    have hBv : ∀ i, B.mulVec v (Fin.castAdd n i) = if i ∈ I₀ then 0 else -N i := fun i => by
      simp only [N, Matrix.mulVec, dotProduct, hv, hBdef, hernandezLeclercMatrix, Matrix.neg_apply,
        Matrix.of_apply,
        Fin.addCases_left, hsym i]
      split_ifs with hi
      · refine sum_eq_zero fun l _ => ?_
        by_cases hl : A (mutableVertex l) i < 0
        · simp [(hI₀ _ _ hl).not.2 (not_not.2 hi)]
        · simp [hl]
      · rw [sum_filter, ← sum_neg_distrib]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : A (mutableVertex l) i < 0
        · simp [hl, (hI₀ _ _ hl).2 hi]
        · simp [hl]
    have hγ : Fin.addCases 0 e₀ + (-Function.extend Subtype.val γ 0 - B.mulVec v) = g₀ := by
      funext u
      induction u using Fin.addCases with
      | left i =>
        have hext : Function.extend Subtype.val γ 0 (Fin.castAdd n i) = γ (mutableEquiv n i) :=
          Subtype.val_injective.extend_apply γ 0 (mutableEquiv n i)
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.addCases_left, Pi.zero_apply,
          hext, hBv, γ, mutableVertex_mutableEquiv, p]
        by_cases hi : i ∈ I₀ <;> simp only [hi, if_true, if_false] <;> ring
      | right i =>
        have hext : Function.extend Subtype.val γ 0 (Fin.natAdd n i) = 0 :=
          Function.extend_apply' _ _ _ (by
            rintro ⟨k, hk⟩
            have := (mem_filter.1 k.2).2
            simp [hk] at this)
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.addCases_right, hext, e₀]
        ring
    obtain ⟨T', hT', e, he, heq, hefroz⟩ := hred γ e₀
    have hlead' := hlead γ e₀
    rw [hγ, heq] at hlead'
    have hz := clusterMonomial_eq_of_hasLeadingExponent hskew hinj hT hT'
      (a := fun u => (a u : ℤ)) (fun _ _ => Int.natCast_nonneg _) he hg₀ hlead'
    have hle : ∀ i, ((γ (mutableEquiv n i)).toNat : ℤ) ≤ e₀ i := fun i => by
      have htv : ∀ {U}, LabelledReachable (x, B) U → ∀ u,
          HasTropicalValue (Fin.natAdd n i) (U.1 u) (if u = Fin.natAdd n i then 1 else 0) :=
        fun hU => hasTropicalValue_of_labelledReachable (l := Fin.natAdd n i)
          (by simp [mutableLabels]) (fun u => hasTropicalValue_X (Fin.natAdd n i) u) hU
      have h1 := hasTropicalValue_prod_zpow univ (fun u => (a u : ℤ)) fun u _ => htv hT u
      have h2 := hasTropicalValue_prod_zpow univ e fun u _ => htv hT' u
      rw [hz] at h1
      have h3 := h1.unique h2
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, hefroz] at h3
      omega
    refine ⟨γ, fun i => (e₀ i).toNat, fun i => ?_, ?_⟩
    · show γ (mutableEquiv n i) ≤ ((e₀ i).toNat : ℤ)
      have := hle i
      omega
    · simp only [← zpow_natCast] at hz ⊢
      rw [hz, ← heq]
      exact congrArg (· * _) (prod_congr rfl fun i _ => by
        rw [Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) (hle i))])
  · rintro ⟨γ, f, hf, rfl⟩
    obtain ⟨T, hT, e, he, heq, hefroz⟩ := hred γ fun i => (f i : ℤ)
    have hnonneg : ∀ u, 0 ≤ e u := fun u => by
      induction u using Fin.addCases with
      | left i => exact he _ (mutableEquiv n i).2
      | right i =>
        have := hf i
        rw [hefroz]
        omega
    refine ⟨T, hT, fun u => (e u).toNat, ?_⟩
    simp only [← zpow_natCast]
    rw [heq]
    exact prod_congr rfl fun u _ => by rw [Int.toNat_of_nonneg (hnonneg u)]

end Cluster
